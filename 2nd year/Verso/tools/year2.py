"""Audit the second-year courses and regenerate their source-linked proof index."""

from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
import argparse
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
SEMESTERS = {
    "Manifolds": 1, "AbstractAlgebra": 1, "FiniteProbability": 1,
    "ComplexPlane": 2, "NumericalLinearAlgebra": 2, "LinearOptimization": 2,
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
DOC = re.compile(r"/-!(.*?)-/", re.S)
HEADING = re.compile(r"^## (\d+)\. (.+)$", re.M)
THEOREM = re.compile(r"^theorem\s+([^\s(:{]+)", re.M)
LINK = re.compile(r"^\[.*?\]\(books/\w+\.pdf#page=\d+\).*\n", re.M)


@dataclass
class Entry:
    name: str
    line: int
    lesson: int
    kind: str


def read(module):
    return (ROOT / "MathBooks" / f"{module}.lean").read_text(encoding="utf-8")


def inspect(module, source):
    """Enforce the edition's one statement, one explanation, one named proof convention."""
    code = DOC.sub(lambda m: re.sub(r".", " ", m[0]), source)
    banned = re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx|example|lemma)\b", code)
    if banned:
        raise ValueError(f"{module}: review {banned[0]}")
    if not code.startswith("import Std\n") or code.count("\nnamespace ") != 1:
        raise ValueError(f"Unexpected module structure in {module}")
    entries = []
    previous = 0
    headings = list(HEADING.finditer(source))
    for i, h in enumerate(headings, 1):
        segment = source[h.start():headings[i].start() if i < len(headings) else None]
        if int(h[1]) != i or segment.count("\nScope. ") != 1:
            raise ValueError(f"{module}: check lesson numbering and scope at {i}")
        if not re.search(r"^(Exercise|Workshop)\. ", segment, re.M):
            raise ValueError(f"{module}: no practice in lesson {i}")
    for match in THEOREM.finditer(code):
        lead = source[previous:match.start()]
        previous = match.end()
        name = match[1]
        lesson = sum(h.start() < match.start() for h in headings)
        labels = re.findall(r"^(Lemma|Theorem|Example|Exercise|Workshop|Proposition|Corollary)\. ", lead, re.M)
        if not lesson or len(labels) != 1 or not re.search(r"^(Proof|Solution)\. ", lead, re.M):
            raise ValueError(f"{module}.{name}: check statement and proof, found {labels}")
        if labels[0] in ("Exercise", "Workshop") and "\nHint. " not in lead:
            raise ValueError(f"{module}.{name}: missing hint")
        entries.append(Entry(name, source.count("\n", 0, match.start()) + 1, lesson, labels[0]))
    if not entries or len(entries) != len(re.findall(r"\btheorem\b", code)):
        raise ValueError(f"Unindexed declarations in {module}")
    return entries


def audit(courses):
    names = [f"MathBooks.{m}.{e.name}" for m, items in courses.items() for e in items]
    query = "".join(f"import MathBooks.{m}\n" for m in courses)
    query += "".join(f"#print axioms {n}\n" for n in names)
    proc = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, input=query,
                          encoding="utf-8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode:
        raise RuntimeError(proc.stdout)
    result = {}
    for line in proc.stdout.splitlines():
        match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line)
        if not match:
            raise ValueError(f"Unexpected audit output: {line}")
        deps = set(match[2].split(", ")) if match[2] else set()
        if deps - ALLOWED:
            raise ValueError(f"Unexpected axiom: {line}")
        result[match[1]] = sorted(deps)
    if set(result) != set(names) or len(result) != len(names):
        raise ValueError("Incomplete audit. Check names and namespaces.")
    return result


def verification(courses, deps):
    out = ["# Year 2 proof index", "",
           f"Lean checks **{len(deps)} named statements** in these six courses. "
           "Select a declaration to read its exact hypotheses and proof. "
           "Each lesson states the domain of the result. A finite calculation or a result "
           "over rational numbers has only the scope specified there.", "",
           "Run `python tools/year2.py` from the project root. This builds the modules, "
           "checks the statement and solution labels, queries `#print axioms` and compares "
           "this index with the sources. The table records the transitive foundational "
           "dependencies reported by Lean. The check does not assess the English prose "
           "or any other collection of exercises.", "",
           "Toolchain · `" + (ROOT / "lean-toolchain").read_text().strip() + "`", ""]
    for module, entries in courses.items():
        source = read(module)
        title = re.search(r"^# (.+)$", source, re.M)[1]
        digest = sha256(source.encode()).hexdigest()
        out += [f"## {title}", "", f"{len(entries)} proofs · SHA-256 of UTF-8 source with LF endings "
                f"`{digest}`", "", "| Lesson | Kind | Declaration | Axioms |",
                "| ---: | --- | --- | --- |"]
        for e in entries:
            axioms = ", ".join(deps[f"MathBooks.{module}.{e.name}"]) or "none"
            out.append(f"| {e.lesson} | {e.kind} | [`{e.name}`](MathBooks/{module}.lean#L{e.line}) | {axioms} |")
        out.append("")
    return "\n".join(out)


def check(update=False):
    courses = {m: inspect(m, read(m)) for m in SEMESTERS}
    deps = audit(courses)
    report = verification(courses, deps)
    index = ROOT / "Verification.md"
    if update:
        index.write_text(report, encoding="utf-8", newline="\n")
    elif report != index.read_text(encoding="utf-8"):
        raise ValueError("Stale proof index. Run python tools/year2.py --update and review the diff.")
    print(f"Checked {len(deps)} declarations. Axioms: {sorted(set().union(*deps.values()))}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--update", action="store_true", help="rewrite Verification.md after checking")
    options = parser.parse_args()
    subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    check(options.update)
