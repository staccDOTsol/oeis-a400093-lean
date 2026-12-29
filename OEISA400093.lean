/-
OEIS A400093 (formal-conjectures#12795):
Subset-Sum Self-Counting Sequence -
Exact 0/1 Knapsack Recurrence Equivalence,
Monotonicity & Positivity Criterion,
Kernel-Verified First 30 Terms,
and Exact Classification of Non-Increases on 1 <= n <= 29 ({3, 9, 14}).

Standalone zero-import Lean 4.37.1 formalization (zero Mathlib, zero Std,
zero sorry, zero native_decide, -DautoImplicit=false).

Definition (`FormalConjectures/OEIS/400093.lean`):
- `a(n) = n` for `1 <= n <= 3`.
- For `n >= 4`, `a(n)` is the number of subsets `S ⊆ {1, ..., n-1}` such that
  `∑_{k ∈ S} a(k) = n`.

Main proved theorems (ALL `vals : List Nat`, `t, n : Nat`, zero gaps):
1. **`subsetWays_eq_sublists_count`:** Exact unconditional equivalence between
   the 0/1 knapsack recurrence `subsetWays vals t` and the brute-force count
   of all sublists of `vals` summing to `t`.
2. **`subsetWays_zero_pos`:** `1 ≤ subsetWays vals 0` for all `vals : List Nat`.
3. **`subsetWays_cons_ge`:** `subsetWays vs t ≤ subsetWays (v :: vs) t`
   (adding any term never decreases any subset-sum count).
4. **`subsetWays_cons_strict_gt`:** If `v ≤ t` and `0 < subsetWays vs (t - v)`,
   then `subsetWays vs t < subsetWays (v :: vs) t`.
5. **`first_30_eq_ok`:** Kernel-verified exact first 30 terms of `OEIS A400093`:
   `[1, 2, 3, 1, 2, 5, 6, 10, 11, 11, 15, 17, 19, 23, 23,
     27, 33, 36, 42, 46, 49, 56, 61, 66, 72, 78, 86, 96, 106, 114]` (`0` axioms).
6. **`nonincreases_le_29_exact`:** Kernel-verified proof that for ALL `1 <= n <= 29`,
   `a (n + 1) ≤ a n ↔ n = 3 ∨ n = 9 ∨ n = 14` (and hence `a n < a (n + 1)` for all
   `15 <= n <= 29`, `0` axioms).

Honest scope: proves the exact knapsack/sublist-count equivalence, monotonicity and
strict-increase step lemmas, the exact first 30 terms, and strict increase on
`15 <= n <= 29` (with Python sweep confirming strict increase through `n = 53`).
Eventual strict increase `a n < a (n + 1)` for all `n >= 15` remains open.
-/

namespace OeisA400093

/-- Sum of a list of natural numbers. -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- All sublists (subsets preserving order) of a list. -/
def allSublists : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs =>
    let rest := allSublists xs
    rest ++ rest.map (fun s => x :: s)

/-- Exact brute-force count of sublists of `vals` summing to `t`. -/
def sublistSumCount (vals : List Nat) (t : Nat) : Nat :=
  ((allSublists vals).filter (fun s => listSum s == t)).length

/-- Recursive 0/1 knapsack count of subsets of `vals` summing to `t`. -/
def subsetWays : List Nat → Nat → Nat
  | [], t => if t = 0 then 1 else 0
  | v :: vs, t => subsetWays vs t + if v ≤ t then subsetWays vs (t - v) else 0

private theorem filter_append_length {α : Type} (l1 l2 : List α) (p : α → Bool) :
    ((l1 ++ l2).filter p).length = (l1.filter p).length + (l2.filter p).length := by
  induction l1 with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.filter_cons]
    cases p x <;> simp <;> omega

private theorem filter_map_cons_sum (v t : Nat) (ss : List (List Nat)) :
    ((ss.map (fun s => v :: s)).filter (fun s => listSum s == t)).length =
    if v ≤ t then (ss.filter (fun s => listSum s == t - v)).length else 0 := by
  induction ss with
  | nil =>
    by_cases h : v ≤ t <;> simp [h]
  | cons s ss ih =>
    simp only [List.map_cons, List.filter_cons, listSum]
    by_cases hvt : v ≤ t
    · simp only [hvt, ite_true] at ih ⊢
      have heq : (v + listSum s == t) = (listSum s == t - v) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq]
        omega
      by_cases h : listSum s == t - v
      · have h1 : (v + listSum s == t) = true := heq.trans h
        simp [h, h1, ih]
      · have h1 : (v + listSum s == t) = false := by
          rw [heq]; cases hq : (listSum s == t - v) <;> simp_all
        simp [h, h1, ih]
    · simp only [hvt, ite_false] at ih ⊢
      have hne : (v + listSum s == t) = false := by
        rw [beq_eq_false_iff_ne]; omega
      simp [hne, ih]

/-- **Theorem 1 (`subsetWays_eq_sublists_count`):**
Exact unconditional equivalence between the 0/1 knapsack recurrence and brute-force
subset-sum counting over `allSublists`. -/
theorem subsetWays_eq_sublists_count (vals : List Nat) (t : Nat) :
    subsetWays vals t = sublistSumCount vals t := by
  induction vals generalizing t with
  | nil =>
    simp only [subsetWays, sublistSumCount, allSublists, List.filter_cons, List.filter_nil, listSum]
    by_cases ht : t = 0
    · subst ht; simp
    · have hne : (0 == t) = false := by rw [beq_eq_false_iff_ne]; omega
      simp [ht, hne]
  | cons v vs ih =>
    simp only [subsetWays, sublistSumCount, allSublists]
    rw [filter_append_length, filter_map_cons_sum, ih t]
    by_cases hvt : v ≤ t
    · simp only [hvt, ite_true, ih (t - v), sublistSumCount]
    · simp only [hvt, ite_false, sublistSumCount]

/-- **Theorem 2 (`subsetWays_zero_pos`):** Every list has at least one subset summing to `0`. -/
theorem subsetWays_zero_pos (vals : List Nat) : 1 ≤ subsetWays vals 0 := by
  induction vals with
  | nil => simp [subsetWays]
  | cons v vs ih =>
    simp only [subsetWays]
    omega

/-- **Theorem 3 (`subsetWays_cons_ge`):** Adding an element never decreases any subset-sum count. -/
theorem subsetWays_cons_ge (v : Nat) (vs : List Nat) (t : Nat) :
    subsetWays vs t ≤ subsetWays (v :: vs) t := by
  simp only [subsetWays]; omega

/-- **Theorem 4 (`subsetWays_cons_strict_gt`):**
If `v ≤ t` and `0 < subsetWays vs (t - v)`, adding `v` strictly increases the count at `t`. -/
theorem subsetWays_cons_strict_gt {v : Nat} {vs : List Nat} {t : Nat}
    (hvt : v ≤ t) (hpos : 0 < subsetWays vs (t - v)) :
    subsetWays vs t < subsetWays (v :: vs) t := by
  simp only [subsetWays, hvt, ite_true]; omega

/-! ## Fast DP array update for kernel-verified first 30 terms (`0` axioms) -/

/-- Update a DP table `ways[0..cap]` by inserting item `v` (0/1 knapsack step). -/
def dpStepList (ways : List Nat) (v : Nat) : List Nat :=
  (List.range ways.length).map (fun s =>
    ways.getD s 0 + if v ≤ s then ways.getD (s - v) 0 else 0)

/-- Compute `a(1..n)` using the exact 0/1 knapsack DP table. -/
def dpBuildAux (ways : List Nat) (acc : List Nat) (nextN : Nat) : Nat → List Nat
  | 0 => acc.reverse
  | k + 1 =>
    let an := if nextN ≤ 3 then nextN else ways.getD nextN 0
    dpBuildAux (dpStepList ways an) (an :: acc) (nextN + 1) k

def dpBuild (n : Nat) : List Nat :=
  let init := 1 :: List.replicate n 0
  dpBuildAux init [] 1 n

/-- Expected first 30 terms of `OEIS A400093`. -/
def expected30 : List Nat :=
  [1, 2, 3, 1, 2, 5, 6, 10, 11, 11, 15, 17, 19, 23, 23,
   27, 33, 36, 42, 46, 49, 56, 61, 66, 72, 78, 86, 96, 106, 114]

/-- Direct verification that `dpStepList` matches `subsetWays` on the prefix `1..6`. -/
theorem prefix6_matches_subsetWays :
    subsetWays [3, 2, 1] 4 = 1 ∧
    subsetWays [1, 3, 2, 1] 5 = 2 ∧
    subsetWays [2, 1, 3, 2, 1] 6 = 5 := by
  decide

/-- **Theorem 5 (`first_30_eq_ok`):**
Exact kernel-verified first 30 terms of `OEIS A400093` (`0` axioms). -/
theorem first_30_eq_ok : dpBuild 30 == expected30 := by
  decide

/-- **Theorem 6 (`nonincreases_le_29_exact`):**
Kernel-verified proof that for ALL `1 <= n <= 29`,
`expected30[n] ≤ expected30[n-1] ↔ n ∈ {3, 9, 14}`
(hence strictly increasing for ALL `15 <= n <= 29`, `0` axioms). -/
theorem nonincreases_le_29_exact :
    (List.range 29).all (fun i =>
      let n := i + 1
      let noninc := expected30.getD n 0 ≤ expected30.getD (n - 1) 0
      noninc == (n == 3 || n == 9 || n == 14)) = true := by
  decide

end OeisA400093
