#!/usr/bin/env python3
"""Check the theorems listed in comparator.json against its permitted axioms.

A lightweight stand-in for part of a Comparator run, driven entirely by comparator.json, so it
needs no change when the checked theorems or the permitted axioms change. With
`lake --no-build --no-ansi --log-level=error lean` (which builds nothing, so run `lake build` and
`lake build Challenge` first; works both with `.lake/build` and with `LAKE_ARTIFACT_CACHE=true`)
it checks that:

1. every name in `theorem_names` is a theorem (`ConstantInfo.thmInfo`) in the environment of the
   challenge module (`Challenge`) and in that of the solution module (`Main`);
2. `#print axioms` on each of them in the solution module reports only axioms listed in
   `permitted_axioms` (in particular no `sorryAx`).

It does not check that the two modules state the same propositions, nor run the kernel replay or
nanoda; Comparator (https://github.com/leanprover/comparator) does that.

usage: python3 scripts/check-axioms.py [--project DIR] [--config comparator.json]
"""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

MARK = "check-axioms:"
KIND = re.compile(rf"^{MARK} (THEOREM|NOT_THEOREM|MISSING) (.+)$", re.MULTILINE)
REPORT = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")


def lean_source(module, names, print_axioms):
    """A Lean file that imports `module`, reports the kind of each name, and optionally prints
    its axioms. Names are passed as string literals and parsed with `String.toName`."""
    literals = ", ".join(json.dumps(name, ensure_ascii=False) for name in names)
    lines = [
        f"import {module}",
        "open Lean in",
        "#eval show CoreM Unit from do",
        "  let env ← getEnv",
        f"  for s in #[{literals}] do",
        "    match env.find? s.toName with",
        f"    | some (.thmInfo _) => IO.println s!\"{MARK} THEOREM {{s}}\"",
        f"    | some _ => IO.println s!\"{MARK} NOT_THEOREM {{s}}\"",
        f"    | none => IO.println s!\"{MARK} MISSING {{s}}\"",
    ]
    if print_axioms:
        lines += [f"#print axioms {name}" for name in names]
    return "\n".join(lines) + "\n"


def run_lean(root, source):
    with tempfile.TemporaryDirectory(prefix="check-axioms-") as temporary:
        path = Path(temporary) / "Check.lean"
        path.write_text(source, encoding="utf-8")
        result = subprocess.run(
            ["lake", "--no-build", "--no-ansi", "--log-level=error", "lean", str(path)],
            cwd=root,
            capture_output=True,
            text=True,
        )
    for stream, text in ((sys.stdout, result.stdout), (sys.stderr, result.stderr)):
        if text:
            print(text, end="" if text.endswith("\n") else "\n", file=stream)
    return result.returncode, result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--project", type=Path, default=Path(__file__).resolve().parent.parent)
    parser.add_argument("--config", type=Path, help="default: <project>/comparator.json")
    args = parser.parse_args()
    root = args.project.resolve()
    config = json.loads((args.config or root / "comparator.json").read_text())
    challenge, solution = config["challenge_module"], config["solution_module"]
    names, permitted = config["theorem_names"], set(config["permitted_axioms"])
    if not names:
        sys.exit("comparator.json lists no theorem_names")

    errors = []
    outputs = {}
    # The two modules declare the same names, so each is checked in its own environment.
    for module, print_axioms in ((challenge, False), (solution, True)):
        code, output = run_lean(root, lean_source(module, names, print_axioms))
        outputs[module] = output
        if code:
            errors.append(f"`lake --no-build --no-ansi --log-level=error lean` on a file importing {module} exited {code}"
                          f" (are `lake build` and `lake build {challenge}` up to date?)")
        kinds = {name: kind for kind, name in KIND.findall(output)}
        for name in names:
            kind = kinds.get(name)
            if kind == "THEOREM":
                print(f"ok: {name} is a theorem in {module}")
            elif kind == "NOT_THEOREM":
                errors.append(f"{name} is declared in {module}, but not as a theorem")
            elif kind == "MISSING":
                errors.append(f"{name} is not declared in {module}")
            else:
                errors.append(f"no declaration report for {name} in {module}")

    reported = {}
    for match in REPORT.finditer(outputs[solution]):
        axioms = {axiom.strip().strip("«»") for axiom in (match.group(2) or "").split(",") if axiom.strip()}
        reported[match.group(1).strip("«»")] = axioms
    for name in names:
        if name not in reported:
            errors.append(f"no `#print axioms` report for {name}")
            continue
        extra = sorted(reported[name] - permitted)
        if extra:
            errors.append(f"{name} depends on axioms not permitted by comparator.json: {', '.join(extra)}")
        else:
            print(f"ok: {name} uses only permitted axioms ({len(reported[name])})")

    for error in errors:
        print(f"::error::{error}")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
