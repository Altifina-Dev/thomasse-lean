"""Check all project declarations in one fresh Lean process, using installed mathlib dependencies."""
from graphlib import TopologicalSorter
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import hashlib
import json
import re
import subprocess
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--work", type=Path, help="Parent directory for the temporary Lean source")
    parser.add_argument("--receipt", type=Path, help="Write a JSON receipt if the check succeeds")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    files = [*sorted((root / "Thomasse").glob("*.lean")), root / "Thomasse.lean", root / "Audit.lean"]
    sources = {".".join(p.relative_to(root).with_suffix("").parts): p.read_bytes() for p in files}
    hashes = {name: hashlib.sha256(content).hexdigest() for name, content in sources.items()}

    external = set()
    bodies = {}
    local_imports = {}
    for name, data in sources.items():
        lines = data.decode("utf-8").splitlines(keepends=True)
        deps = []
        body = []
        for line in lines:
            if line.startswith("import "):
                imported = line.removeprefix("import ").strip()
                if imported in sources:
                    deps.append(imported)
                else:
                    if imported == "Thomasse" or imported.startswith("Thomasse."):
                        raise ValueError(f"Missing source module {imported}")
                    external.add(imported)
            else:
                body.append(line)
        local_imports[name] = deps
        bodies[name] = "".join(body)
    order = list(TopologicalSorter(local_imports).static_order())
    combined = "".join(f"import {name}\n" for name in sorted(external))
    for name in order:
        combined += f"\n-- Original module {name}\nsection\n" + bodies[name] + "\nend\n"
    version = subprocess.check_output([args.lean, "--version"], text=True, encoding="utf-8").strip()
    pinned = (root / "lean-toolchain").read_text(encoding="utf-8").strip().split(":v")[-1]
    if f"version {pinned}," not in version:
        raise ValueError(f"Expected Lean {pinned}, found {version}")
    data = combined.encode("utf-8")
    with TemporaryDirectory(dir=args.work) as temp:
        temp = Path(temp)
        (temp / "Check.lean").write_bytes(data)
        proc = subprocess.run([args.lean, "-DwarningAsError=true", "Check.lean"], cwd=temp,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        output = proc.stdout.decode("utf-8", errors="replace").strip()
        sys.stdout.buffer.write(proc.stdout)
        sys.stdout.buffer.flush()
        proc.check_returncode()
    axioms = {}
    for theorem in ["Thomasse.strict_thomasse", "Thomasse.thomasse"]:
        match = re.search(r"'" + re.escape(theorem) + r"' depends on axioms:\s*\[([^\]]*)\]", output)
        if not match:
            raise ValueError(f"No axiom audit for {theorem}")
        axioms[theorem] = sorted(a.strip() for a in match.group(1).split(","))
        if axioms[theorem] != sorted(["propext", "Classical.choice", "Quot.sound"]):
            raise ValueError(f"Unexpected axioms for {theorem}: {axioms[theorem]}")
    if args.receipt:
        receipt = dict(compiler=version, modules=hashes, combined_source_sha256=hashlib.sha256(data).hexdigest(),
                       project_module_imports_in_combined_source=0, axioms=axioms)
        args.receipt.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
