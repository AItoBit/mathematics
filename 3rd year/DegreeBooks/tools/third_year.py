"""Index the third-year books and check every named result with Lean."""
from pathlib import Path
import json
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
VOLUMES = {
    "Probability": (1, "Probability and Measure"),
    "Topology": (1, "General Topology"),
    "Loops": (1, "Loops, Surfaces and Coverings"),
    "Equations": (1, "Differential Equations and Boundary Data"),
    "Curves": (2, "Differential Geometry of Curves and Surfaces"),
    "Fourier": (2, "Fourier Analysis"),
    "Numerical": (2, "Numerical Analysis"),
    "Operations": (2, "Operations Research"),
    "Inference": (2, "Statistical Inference"),
}
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def dependencies():
    return sorted({name for module in VOLUMES
                   for name in re.findall(r"^import (Mathlib[\w.]*)",
                                          (ROOT / "MathBooks" / (module + ".lean")).read_text(
                                              encoding="utf-8"), re.M)})


def inventory():
    books = {}
    for module, (semester, title) in VOLUMES.items():
        path = ROOT / "MathBooks" / (module + ".lean")
        text = path.read_text(encoding="utf-8")
        chapters = []
        for number, content in enumerate(re.split(r"^## \d+\. ", text, flags=re.M)):
            if not number:
                continue
            heading = content.splitlines()[0]
            if f"## {number}. {heading}" not in text or not re.search(r"^Scope\.", content, re.M):
                raise ValueError(f"Check numbering or scope in {module} {number}")
            code = re.sub(r"/-.*?-/", "", "/-!" + content, flags=re.S)
            code = re.sub(r"--.*", "", code)
            names = re.findall(r"^(?:theorem|lemma)\s+([^\s(:{]+)", code, re.M)
            if not names:
                raise ValueError(f"Check declaration names in {module} {number}")
            activities = re.split(r"^(?:Exercise|Workshop)\. ", content, flags=re.M)[1:]
            if not activities:
                raise ValueError(f"No worked practice in {module} {number}")
            for activity in activities:
                if not re.search(r"^Hint\. .*?^Solution\. .*?^-/\s*.*?^(?:theorem|lemma) ",
                                 activity, re.M | re.S):
                    raise ValueError(f"Missing hint, solution or Lean proof in {module} {number}")
            chapters.append({"heading": heading, "names": names})
        code = re.sub(r"--.*", "", re.sub(r"/-.*?-/", "", text, flags=re.S))
        if re.search(r"\b(sorry|admit|sorryAx|axiom|unsafe|native_decide|example|opaque)\b", code):
            raise ValueError(f"Unverified or anonymous result in {module}")
        if not chapters or len(re.findall(r"\b(?:theorem|lemma)\b", code)) != sum(
                len(c["names"]) for c in chapters):
            raise ValueError(f"Unindexed results in {module}")
        books[module] = {"title": title, "semester": semester, "chapters": chapters}
    return books


def audit():
    books = inventory()
    names = [f"MathBooks.{m}.{n}" for m, b in books.items()
             for c in b["chapters"] for n in c["names"]]
    if len(set(names)) != len(names):
        raise ValueError("Duplicate declaration")
    src = "\n".join([f"import MathBooks.{m}" for m in books] +
                    [f"#print axioms {n}" for n in names])
    proc = subprocess.run(["lake", "env", "lean", "--stdin"], input=src + "\n",
                          capture_output=True, encoding="utf-8", cwd=ROOT)
    if proc.returncode:
        raise RuntimeError(proc.stderr + proc.stdout)
    deps = {}
    for name in names:
        match = re.search(r"'" + re.escape(name) +
                          r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                          proc.stdout)
        if not match:
            raise ValueError(f"No Lean audit response for {name}\n{proc.stdout[:500]}")
        used = sorted(x.strip() for x in (match[1] or "").split(",") if x.strip())
        if set(used) - STANDARD:
            raise ValueError(f"{name} uses additional axioms {used}")
        deps[name] = used
    data = {"toolchain": (ROOT / "lean-toolchain").read_text().strip(),
            "mathlib": next(p["rev"] for p in json.loads(
                (ROOT / "lake-manifest.json").read_text())["packages"] if p["name"] == "mathlib"),
            "books": books, "axioms": deps}
    dest = ROOT / ".lake/build/third-year.json"
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"Checked {len(deps)} declarations in {len(books)} volumes. Report in {dest}")
    return data


if __name__ == "__main__":
    audit()
