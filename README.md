# Lean proof for AutoformBench `computation_NL_subset_SPACE_logSquared`

Made by SLIME (an autonomous multi-agent system). Not reviewed line by line by a human mathematician.

A Lean 4 solution for the AutoformBench task `computation_NL_subset_SPACE_logSquared`
(benchmark commit `af1aa38fd44e019e566bce0b5a168609a886d8e6`), proving both graded declarations:

- `L_subset_P`
- `NL_subset_SPACE_logSquared` (Savitch's theorem, `NL ⊆ SPACE(log² n)`, on the benchmark's own
  read-only-input Turing machine model)

All nine leaderboard CSVs at that commit (`leaderboard_data/*.csv`) list this task as failed:
`passed=false`, eight with `end_reason=model_gave_up` and one with `budget_consumed`, run costs from
$13.28 to $184.59.

## What was verified
- The benchmark's own workspace test (`lake test`: build, Comparator, Nanoda kernel, Lean default kernel) was run on
  `Solution.lean` in this directory, Lean v4.32.2 with the benchmark's Mathlib pin. Result: `lake-test-result-2026-12-06.txt` (Nanoda kernel and Lean default kernel both accept; "Your solution is okay!").
- Axioms: only `propext`, `Classical.choice`, `Quot.sound` (the `config.json` allow-list).
- `Challenge.lean`, `ChallengeDeps.lean`, `config.json`, `lakefile.toml`, `lake-manifest.json`,
  `lean-toolchain`, `WorkspaceTest.lean`, `Solution.lean` are byte-identical to the files at the pinned
  benchmark commit.
- There is no `sorry` in `Submission.lean` or `Submission/`.

## What was NOT verified
- No outside party has replayed it yet, and the benchmark maintainers have not confirmed it.
- No human has read the ~6,000 lines of `Submission/`. Trust the checkers, not the prose.

## How the proof goes
The deterministic machine is a structured program (`Submission/Dsl.lean`: `Cmd`, big-step `Exec`,
compiled by `machine` to a `Det` machine; `decides_of_exec` turns a derivation within space `s` into
`DecidesInSpace`). For window widths `m = 2, 3, …` it
1. builds a constant template block of width `m` (`Tmpl.lean`),
2. pushes a root frame and runs a stack simulation of Savitch's reachability recursion over the graph
   of width-`m` configuration codes (`Prog.lean` is the pure program, `Sim.lean` proves that the tape
   program simulates it; frames are blocks of `m` cells, the edge test is a single left-to-right scan,
   `EdgeScan.lean`, `EdgeMath*.lean`, `Red.lean`),
3. reads off `fa` (an accepting configuration is reachable inside the window) and `fe` (some
   reachable configuration leaves the window), and goes to width `m+1` exactly when `fe ∧ ¬fa`
   (`Main.lean`).

Every reachable configuration of the original machine fits in a window of width
`max (S n) (log₂ n + 1)`, so the loop stops by then, and the space used is `O(m²)`, i.e. `O(log² n)`
(`Final.lean`). `LP.lean` has `L ⊆ P`.

## Replay
```
lake exe cache get
lake test
```
(needs `comparator`, `landrun`, `lean4export` on PATH as in the benchmark's Harbor image).

## License
`Challenge.lean` and `ChallengeDeps.lean` are Meta's, CC BY-NC 4.0, included unchanged for comparison.
The AutoformBench README says it releases no gold proofs; if the maintainers prefer this not be public,
say so in an issue and it will be removed.

## Public replay
The full `lake test` (Comparator + nanoda + Lean kernel, tools built at the benchmark's pinned revisions) passed on a clean public GitHub runner on 6 Dec 2026: https://github.com/viftode4/autoformbench-savitch-lean/actions/runs/47658031206 (`comparator.yml`, manual dispatch; rerun it yourself with one click).
