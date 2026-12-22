import OMAReductions.R_oeis_a214625_R1

-- Credit: @TehCoesy
namespace OMA.R_oeis_a214625_R1_H2_R2

open OMA.S_oeis_a214625

-- The bound may depend on the starting point.
def H1 : Prop := ∀ n : ℕ, 100 < n → ∃ B : ℕ, ∀ i : ℕ, fdCount (g^[i] n) ≤ B

-- An independent arithmetic target: assign disjoint sets of primes to
-- consecutive positions and use simultaneous congruences.
def H2 : Prop := ∀ B n : ℕ, ∃ a : ℕ, n < a ∧
    ∀ x : ℕ, a ≤ x → x < a + B → B < x.primeFactors.card

lemma lower (x : ℕ) : x.primeFactors.card ≤ fdCount x := by
  calc
    _ = ∑ _p ∈ x.primeFactors, (1 : ℕ) := by simp
    _ ≤ fdCount x := by
      unfold fdCount
      apply Finset.sum_le_sum
      intro p hp
      have h : x.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
      exact List.sum_pos_iff_exists_pos_nat.mpr
        ⟨_, List.getLast_mem (Nat.digits_ne_nil_iff_ne_zero.mpr h),
          Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 2 h)⟩

theorem main : H1 → H2 → OMA.R_oeis_a214625_R1.H2 := by
  intro h1 h2 n hn _
  obtain ⟨B,hB⟩ := h1 n hn
  obtain ⟨a,ha,block⟩ := h2 B n
  have below (i : ℕ) : g^[i] n < a := by
    induction i with
    | zero => exact ha
    | succ i ih =>
      by_contra! h
      have jump : g^[i+1] n < a + B := by
        rw [Function.iterate_succ_apply']
        rw [g]
        have := hB i
        omega
      exact (not_lt_of_ge ((lower _).trans (hB (i+1)))) (block _ h jump)
  by_contra! miss
  have growth (i : ℕ) : n + i ≤ g^[i] n := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have pos := (Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr
        (show 1 < g^[i] n by omega))).trans_le (lower _)
      have := miss i
      rw [Function.iterate_succ_apply']
      rw [g]
      omega
  have := growth a
  have := below a
  omega

end OMA.R_oeis_a214625_R1_H2_R2
