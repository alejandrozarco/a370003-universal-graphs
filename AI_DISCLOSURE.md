# AI disclosure

The code, encodings, Lean files and this text were written by an AI assistant (Claude, Anthropic)
working on the depositor's instructions, on 15 December 2026. The depositor chose the problem and
directed the work. The results have been checked by the programs listed in README.md, but no human
has reviewed the proofs line by line. Independent checks and corrections are welcome.

## a(7) ≥ 16 (added 28 December 2026)

The proof of a(7) ≥ 16 (`lean7/`, `code/a7/`, `PROOF_a7.md`, `reproduce_a7.sh`) and the texts that describe
it were written by the same AI assistant in December 2026 and finished on 28 December 2026. The depositor
chose the problem and directed the work.

- The work was divided among several AI agents (instances of the assistant) running in parallel: the
  encoding and the SAT proofs, the Lean modules, and the packaging.
- Intermediate results (the encoding and its SAT proofs, the placement theorem, the LRAT check in Lean) were
  re-checked by separate AI agents that had not produced them. The finished Lean proof was audited by two
  further AI agents. One rebuilt it independently and examined what it trusts (axioms,
  `native_decide`, the compiled environment). The other examined whether the Lean statement and the four
  formulas say what is meant: it wrote its own encoder from the Lean definitions, checked the proof files
  with a separate checker, and confirmed that changed inputs make the build fail.
- No human wrote the proofs, and no human has reviewed them line by line. The audits were done by AI agents,
  not by people.

## Kernel-only version (added 2 January 2027)

`lean7k/` (the checker, its correctness proof, the loader and the scripts) and the changes to the texts made with it were
written by the same AI assistant. The depositor asked for the case for a(7) ≥ 16 to be strengthened and for the repository
to be updated. Several AI agents reviewed the checker, the loader, the scripts and the texts; two of them tried damaged inputs on
an earlier version of the loader. No human has reviewed it line by line.

What is checked mechanically, and by which program, is listed in README.md, `lean7/README.md`, `lean7k/README.md` and CHECKS.txt.
