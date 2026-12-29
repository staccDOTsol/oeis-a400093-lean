> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# OEIS A400093 (Lean 4.37.1)

Standalone, zero-import Lean `4.37.1` formalization targeting `google-deepmind/formal-conjectures#12795` (OEIS A400093: subset-sum self-counting sequence).

Author: [@staccoverflow](https://x.com/staccoverflow)

## Contents

- `OEISA400093.lean` (`180` lines, `7,664` bytes, SHA256 `4e6cbff23043c46aae96ef2b270d7240e3f26e2b8d567335b16d1d0c5ec81025`)
  - Zero imports (no Mathlib, no Std)
  - Zero `sorry`, zero `native_decide`, zero errors, zero warnings under `-DautoImplicit=false`

## Proved Theorems

1. `OeisA400093.subsetWays_eq_sublists_count`: Exact equivalence between the 0/1 knapsack recurrence `subsetWays vals t` and brute-force sublist-sum counting `sublistSumCount vals t`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
2. `OeisA400093.subsetWays_zero_pos`: `1 <= subsetWays vals 0` for all `vals : List Nat`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
3. `OeisA400093.subsetWays_cons_ge`: `subsetWays vs t <= subsetWays (v :: vs) t`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
4. `OeisA400093.subsetWays_cons_strict_gt`: If `v <= t` and `0 < subsetWays vs (t - v)`, then `subsetWays vs t < subsetWays (v :: vs) t`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
5. `OeisA400093.prefix6_matches_subsetWays`: Exact `subsetWays` verification for `a(4) = 1`, `a(5) = 2`, `a(6) = 5`.
   Axioms: none (`0` axioms).
6. `OeisA400093.first_30_eq_ok`: Kernel-verified first 30 terms of `OEIS A400093` via `dpBuild 30`.
   Axioms: `[propext, Classical.choice]`.
7. `OeisA400093.nonincreases_le_29_exact`: Kernel-verified proof that for all `1 <= n <= 29`, `expected30[n] <= expected30[n - 1] <-> n ∈ {3, 9, 14}` (hence strict increase on `15 <= n <= 29`).
   Axioms: `[propext, Classical.choice]`.

## Docstring Notes

The `.lean` file is kept byte-for-byte identical to the audited build:

- Lines 28-33, 134, 165-166, and 172 mention `0` axioms next to `first_30_eq_ok` and `nonincreases_le_29_exact`; their actual axiom list is `[propext, Classical.choice]` (while `prefix6_matches_subsetWays` depends on `0` axioms).
- Agreement between the array-based DP `dpBuild` and the recursive `subsetWays` is kernel-checked on the prefix `1..6` (`prefix6_matches_subsetWays`), rather than proved for general `n`.

## Honest Scope

This formalization proves the exact knapsack / sublist-count equivalence, monotonicity and strict-increase step lemmas, the exact first 30 terms, and exact classification of non-increases on `1 <= n <= 29` (an offline Python sweep confirmed strict increase through `n = 53`). Eventual strict increase `a n < a (n + 1)` for all `n >= 15` remains open.

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false OEISA400093.lean
shasum -a 256 -c SHA256SUMS.txt
```
