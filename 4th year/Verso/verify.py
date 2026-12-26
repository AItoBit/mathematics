"""Regenerate the statement index and audit the imported courses in one Lean process."""

import argparse
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
BOOKS = ROOT / ".lake/packages/math-books"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
HEADER = re.compile(r"^## (\d+)\. (.+)$", re.M)
DECL = re.compile(r"^(?:(?:noncomputable|protected|private|scoped) )*(theorem|lemma|def|abbrev|structure|instance) +([\w'.]+)", re.M)


def courses():
    workshop = ROOT / "YearFour.lean"
    source = workshop.read_text(encoding="utf-8")
    yield "YearFour", "Five workshop solutions", workshop
    for mod in re.findall(r"^public import MathBooks\.(\w+)$", source, re.M):
        path = BOOKS / "MathBooks" / (mod + ".lean")
        title = re.search(r"^# (.+)$", path.read_text(encoding="utf-8"), re.M)[1]
        yield f"MathBooks.{mod}", title, path


def entries(path):
    source = path.read_text(encoding="utf-8")
    heads = list(HEADER.finditer(source))
    code = re.sub(r"/-.*?-/|--[^\n]*", lambda m: " " * len(m[0]), source, flags=re.S)
    # Replace comments with spaces while retaining line breaks and offsets.
    code = "".join("\n" if c == "\n" else v for c, v in zip(source, code))
    if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx|example|opaque)\b", code):
        raise ValueError(f"Unverified or unindexed code in {path.name}")
    for m in DECL.finditer(code):
        heading = next(h for h in reversed(heads) if h.start() < m.start())
        yield int(heading[1]), m[1], m[2], source.count("\n", 0, m.start()) + 1


def dependencies(names):
    commands = ["module", "import YearFour"]
    for name in names:
        commands += [f"#check @{name}", f"#print axioms {name}"]
    p = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, check=True,
                       encoding="utf-8", input="\n".join(commands) + "\n", stdout=subprocess.PIPE)
    result = {}
    for name in names:
        hit = re.search(r"^'" + re.escape(name) +
                        r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
                        p.stdout, re.M)
        if not hit:
            raise ValueError(f"Missing axiom report for {name}")
        used = {s.strip() for s in (hit[1] or "").split(",") if s.strip()}
        if used - ALLOWED:
            raise ValueError(f"Unexpected dependencies for {name}: {used - ALLOWED}")
        result[name] = sorted(used)
    return result


def render(results):
    packages = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]
    revision = next(p["rev"] for p in packages if p["url"] == "https://github.com/AItoBit/math-books")
    base = f"https://github.com/AItoBit/math-books/blob/{revision}/"
    lines = ["# Verification register", "",
             f"Lean 4.36.0 checked {len(results)} named declarations. Select a name to inspect its exact "
             "type, hypotheses and proof. The first table uses problem numbers. The other tables use "
             "chapter numbers from the linked course. Each course PDF includes a page index.", "",
             "The final column lists the transitive dependencies reported by Lean. "
             "P means \x60propext\x60, C means \x60Classical.choice\x60 and Q means \x60Quot.sound\x60. "
             "A dash means that Lean reported no axioms. Definitions and structures do not count as proofs. "
             "Checking the code does not establish that the prose captures every hypothesis.", "",
             "Run \x60python verify.py\x60 from the project directory to compare this register with a fresh build.", ""]
    for namespace, title, path in courses():
        prefix = path.name if namespace == "YearFour" else base + "MathBooks/" + path.name
        lines += [f"## {title}", ""]
        if namespace != "YearFour":
            lines += [f"[Print edition]({base}Year%204/Semester%202/{path.stem}.pdf)", ""]
        lines += ["| No. | Kind | Declaration | Axioms |", "| ---: | --- | --- | --- |"]
        for n, kind, name, line in entries(path):
            deps = results[namespace + "." + name]
            letters = " ".join(tag for key, tag in [
                ("propext", "P"), ("Classical.choice", "C"), ("Quot.sound", "Q")] if key in deps)
            lines.append(f"| {n} | {kind} | [\x60{name}\x60]({prefix}#L{line}) | {letters or '—'} |")
        lines.append("")
    return "\n".join(lines)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Replace the register after an intentional update")
    args = parser.parse_args()
    subprocess.run(["lake", "build", "YearFour"], cwd=ROOT, check=True)
    names = [ns + "." + name for ns, _, path in courses() for _, _, name, _ in entries(path)]
    if not names or len(names) != len(set(names)):
        raise ValueError("Missing or repeated names in the register")
    text = render(dependencies(names))
    target = ROOT / "Verification.md"
    if args.write:
        target.write_text(text, encoding="utf-8")
    elif target.read_text(encoding="utf-8") != text:
        raise ValueError("The declaration register is out of date")
    print(f"Checked {len(names)} declarations.")
