# Lean measurements

Each row of a runs file gives the module, exit status, elapsed seconds,
maximum RSS in KiB, swaps and SHA-256 of the Lean source. Each axioms file
pairs the module with the output of its `#print axioms` commands. Source
hashes distinguish successive edits. The final successful row for each
module refers to the source in the commit adding the receipt.

The clean run starts with the bytecode sources at 5caea1c3148, the strategy
merge at a533f22c7b2 and the six Zk modules at 8344866da0a. The relation
uses the initial lane embedding. The initial object directory was empty.
The first attempt at P4.Honest lacked the lean436/ZK sources. After adding
the directory I resumed with the same objects. The 418 modules in the
closure compiled once each successfully. Bytecode.Headlines adds the
remaining axiom queries. The checked libraries were Lean 4.36.0-rc2,
Aeneas 0d21a9ec and Mathlib 9d581dff. Each invocation used the command
in bytecode-check.sh, one at a time with a 900 second timeout, one Lean
thread, a 6 GiB high watermark, an 8 GiB limit and no swap.

The renamed files (renamed-runs.tsv, renamed-axioms.tsv, renamed-audit.txt)
record the clean replay of the renamed tree described in section 7 of
REPLAY-PIN.md: two segments of one run over the same source and object
directories, the second after supplying the input files that
FitsVectors.lean, TestCases.lean and FixtureHints.lean read.
