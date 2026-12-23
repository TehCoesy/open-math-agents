import OMAReductions.R_oeis_a265416_R1
import Mathlib.Dynamics.PeriodicPts.Defs

-- Reduction oeis-a265416.R1.H2.R2 of step oeis-a265416.R1.H2
-- Credit: @TehCoesy

namespace OMA.R_oeis_a265416_R1_H2_R2
open OMA.S_oeis_a265416

-- An initially increasing run must end.
def H1 : Prop := ∀ n : ℕ, 100 < n → ∃ k : ℕ, T (T^[k] n) ≤ T^[k] n

-- Only strict valleys need a return certificate. The return time has no upper bound.
def H2 : Prop := ∀ x : ℕ, ¬ Even x → (∃ y, T y = x ∧ x < y) → x < T x →
    ∃ k : ℕ, T (T^[k] x) ≤ x

lemma prefixBound (x t : ℕ) :
    ∃ B : ℕ, ∀ i : ℕ, i < t → T^[i] x ≤ B := by
  induction t with
  | zero => exact ⟨0, by intros; omega⟩
  | succ t ih =>
    obtain ⟨B, h⟩ := ih
    refine ⟨max B (T^[t] x), ?_⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
    · exact le_trans (h i lt) (le_max_left _ _)
    · exact le_max_right _ _

lemma liftBound (x t : ℕ)
    (h : ∃ B : ℕ, ∀ i : ℕ, T^[i] (T^[t] x) ≤ B) :
    ∃ B : ℕ, ∀ i : ℕ, T^[i] x ≤ B := by
  obtain ⟨B, hb⟩ := h
  obtain ⟨C, hc⟩ := prefixBound x t
  refine ⟨max C B, ?_⟩
  intro i
  by_cases hi : i < t
  · exact le_trans (hc i hi) (le_max_left _ _)
  · have h' := hb (i - t)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : t ≤ i)] at h'
    exact le_trans h' (le_max_right _ _)

lemma cycleBound (x k : ℕ) (h : T (T^[k] x) = x) :
    ∃ B : ℕ, ∀ i : ℕ, T^[i] x ≤ B := by
  have hp : Function.IsPeriodicPt T (k + 1) x := by
    change T^[k + 1] x = x
    rw [Function.iterate_succ_apply', h]
  obtain ⟨B, hb⟩ := prefixBound x (k + 1)
  refine ⟨B, fun i => ?_⟩
  rw [← hp.iterate_mod_apply i]
  exact hb _ (Nat.mod_lt _ (Nat.succ_pos k))

-- Preserve the incoming descent at the first crossing of the starting level.
lemma downBound (h2 : H2) (x : ℕ) (hin : ∃ y, T y = x ∧ x < y) :
    ∃ B : ℕ, ∀ i : ℕ, T^[i] x ≤ B := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    have ret : ∃ k : ℕ, T (T^[k] x) ≤ x := by
      by_cases up : x < T x
      · apply h2 x _ hin up
        intro ev
        rw [T, if_pos ev] at up
        omega
      · exact ⟨0, le_of_not_gt up⟩
    let k := Nat.find ret
    have cross : T (T^[k] x) ≤ x := Nat.find_spec ret
    rcases cross.eq_or_lt with he | hl
    · exact cycleBound x k he
    have prev : x ≤ T^[k] x := by
      cases hk : k with
      | zero => exact le_rfl
      | succ j =>
        rw [Function.iterate_succ_apply']
        exact le_of_lt (lt_of_not_ge (Nat.find_min ret (show j < k by omega)))
    apply liftBound x (k + 1)
    rw [Function.iterate_succ_apply']
    exact ih _ hl ⟨_, rfl, lt_of_lt_of_le hl prev⟩

theorem main : H1 → H2 → OMA.R_oeis_a265416_R1.H2 := by
  intro h1 h2 n hn _
  obtain ⟨k, hk⟩ := h1 n hn
  rcases hk.eq_or_lt with he | hl
  · exact liftBound n k (cycleBound _ 0 he)
  · apply liftBound n (k + 1)
    rw [Function.iterate_succ_apply']
    exact downBound h2 _ ⟨_, rfl, hl⟩
end OMA.R_oeis_a265416_R1_H2_R2
