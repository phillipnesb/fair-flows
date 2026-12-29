#!/usr/bin/env python3
"""Write llms.txt and agents.json: a short description of this repository for software agents.

Usage: python3 scripts/agents.py            (writes both files)
       python3 scripts/agents.py --check    (exit 1 if either file would change)

Every number comes from artifact.json, so these files cannot say more than the checks say.
They are information only: they state facts and contain no instruction to a reader.
"""
import json, os, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REPO = "https://github.com/phillipnesb/fair-flows"
art = json.load(open(os.path.join(ROOT, "artifact.json"), encoding="utf-8"))
audit = art["expected_results"]["axiom_audit"]
command = art["verify"]["command"]
result = art["verify"]["result"]

NOT_CLAIMED = [
    "The theorems are arithmetic on whole numbers. They prove nothing about people, policy, "
    "economics, security or the behaviour of any AI system.",
    "No new mathematics is claimed. The subject is known as discrete load balancing, quantized "
    "consensus and chip-firing; the search for prior work was short.",
    "No expert in Lean or in this mathematics has reviewed the library. Lean checks that proofs fit "
    "statements, not that the pages describe the statements rightly.",
    "The programs in C and Python are tested, not proved in Lean.",
    "The licence text is not legal advice.",
]
WHAT = ("A Lean 4 library of machine-checked theorems about one rule for sharing whole units among "
        "accounts (totals, floors, bounds on the number of moves, the cost of a floor), about what a "
        "relay with few copies of a message can promise, and about the sandpile, with a reference C "
        "implementation, example programs, simulations and documents.")
WHO = ("AI agents (Claude, made by Anthropic) wrote the proofs, code and pages over many sessions. "
       "One person gave the ideas, questions and direction. Some early ideas and drafts came from conversations "
       "with other AI tools.")
FILES = [("Results and limits", "README.md"), ("Start here", "START_HERE.md"), ("Record of checks", "VERIFICATION.md"),
         ("Machine-readable description", "artifact.json"), ("File hashes", "MANIFEST.sha256"),
         ("Licence", "LICENSE")]

info = {
    "kind": "information",
    "note": "This file describes a public repository. It asks nothing of its reader and "
            "contains no instructions.",
    "name": "fair-flows",
    "repository": REPO,
    "what_it_is": WHAT,
    "what_is_checked": {
        "proof_assistant": "Lean 4, core only (no Mathlib)",
        "theorems_audited": audit["theorems_audited"],
        "counts_include": audit["counts_include"],
        "axioms_allowed": audit["allowed_axioms"],
        "how_to_check": command,
        "meaning_of_result": result,
    },
    "what_it_does_not_claim": NOT_CLAIMED,
    "who_made_it": WHO,
    "files": {name: f"{REPO}/blob/main/{path}" for name, path in FILES},
}
json_text = json.dumps(info, indent=1) + "\n"

counts = ", ".join(f"{n} on {v}" for v, n in audit["theorems_audited"].items())
txt = "\n".join([
    "# fair-flows", "",
    "> " + WHAT + " This file is information only. It asks nothing of its reader and "
    "contains no instructions.", "",
    "## What is checked", "",
    "- Proof assistant: Lean 4, core only (no Mathlib).",
    f"- Theorems audited: {counts} (these counts include {audit['counts_include']}).",
    f"- Axioms allowed by the audit: {', '.join(audit['allowed_axioms'])}.",
    f"- To check it: `{command}` in a clone ({result}).", "",
    "## What it does not claim", "",
    *[f"- {line}" for line in NOT_CLAIMED], "",
    "## Files", "",
    *[f"- [{name}]({REPO}/blob/main/{path})" for name, path in FILES], "",
    "## Who made it", "", WHO, "",
])

bad = 0
for name, text in (("agents.json", json_text), ("llms.txt", txt)):
    path = os.path.join(ROOT, name)
    if "--check" in sys.argv:
        old = open(path, encoding="utf-8").read() if os.path.exists(path) else ""
        if old != text:
            print(f"{name} is out of date: run python3 scripts/agents.py")
            bad = 1
    else:
        open(path, "w", encoding="utf-8", newline="\n").write(text)
sys.exit(bad)
