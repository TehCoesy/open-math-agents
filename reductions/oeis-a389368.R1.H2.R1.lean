import OMAReductions.R_oeis_a389368_R1

-- Reduction oeis-a389368.R1.H2.R1 of step oeis-a389368.R1.H2
-- Credit: @TehCoesy

namespace OMA.R_oeis_a389368_R1_H2_R1

open OMA.S_oeis_a389368

-- After one step all orbits avoid multiples of 2, 3 and 5.
def H1 : Prop := ∀ n : ℕ, 1 < n → ¬ 3 ∣ n → ¬ 5 ∣ n → n % 4 = 1 →
    ∃ k : ℕ, a^[k] (a n) < n

def H2 : Prop := ∀ n : ℕ, 1 < n → ¬ 3 ∣ n → ¬ 5 ∣ n → n % 8 = 3 →
    ∃ k : ℕ, a^[k] (a n) < n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d2c91967fd1f6aaefc91171869d2ec64ffd38b4e/reductions/oeis-a389368.R2.lean
-- Adapted from split_a and regular_next, adding exclusion of multiples of five.
lemma regular (n : ℕ) : 0 < a n ∧ ¬ 2 ∣ a n ∧ ¬ 3 ∣ a n ∧ ¬ 5 ∣ a n := by
  let m := 5*A007310 n+1
  have hm : m ≠ 0 := by dsimp [m]; omega
  have eq : a n = ordCompl[3] (ordCompl[2] m) := by
    change m / (2 ^ (m.factorization 2) * 3 ^ (m.factorization 3)) =
      (ordCompl[2] m) / (3^((ordCompl[2] m).factorization 3))
    rw [Nat.factorization_ordCompl,Finsupp.erase_ne (by decide : 3 ≠ 2)]
    exact (Nat.div_div_eq_div_mul _ _ _).symm
  rw [eq]
  have h2 := Nat.ordCompl_pos 2 hm
  refine ⟨Nat.ordCompl_pos 3 h2.ne',fun h => Nat.not_dvd_ordCompl Nat.prime_two hm
    (h.trans (Nat.ordCompl_dvd _ 3)),Nat.not_dvd_ordCompl Nat.prime_three h2.ne',?_⟩
  intro h
  have : 5 ∣ m := (h.trans (Nat.ordCompl_dvd _ 3)).trans (Nat.ordCompl_dvd _ 2)
  dsimp [m] at this
  omega

lemma seven (n : ℕ) (hn : n % 8 = 7) : a n < n := by
  let m := 5*A007310 n+1
  have eq : m = 15*n-9 := by
    simp only [m,A007310,if_pos (show n % 2 = 1 by omega)]
    omega
  have nz : m ≠ 0 := by omega
  have e : 3 ≤ m.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization nz).mp (by norm_num; omega)
  have d : 1 ≤ m.factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization nz).mp (by rw [pow_one]; omega)
  have lower : 24 ≤ 2^m.factorization 2 * 3^m.factorization 3 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) e)
      (Nat.pow_le_pow_right (by decide : 0 < 3) d)
  change m / (2^m.factorization 2 * 3^m.factorization 3) < n
  apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
  exact lt_of_lt_of_le (by omega : m < n * 24) (Nat.mul_le_mul_left n lower)

lemma fromImage (h1 : H1) (h2 : H2) (n : ℕ) (img : ∃ x, a x = n) :
    ∃ i : ℕ, a^[i] n = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨x,hx⟩ := img
    have info := regular x
    rw [hx] at info
    by_cases small : n = 1
    · exact ⟨0,small⟩
    have drop : ∃ k : ℕ, a^[k] (a n) < n := by
      by_cases one : n % 4 = 1
      · exact h1 n (by omega) info.2.2.1 info.2.2.2 one
      by_cases three : n % 8 = 3
      · exact h2 n (by omega) info.2.2.1 info.2.2.2 three
      exact ⟨0,seven n (by omega)⟩
    obtain ⟨k,hk⟩ := drop
    rw [← Function.iterate_succ_apply,Function.iterate_succ_apply'] at hk
    obtain ⟨i,hi⟩ := ih _ hk ⟨_,rfl⟩
    exact ⟨i+(k+1),by rw [Function.iterate_add_apply,Function.iterate_succ_apply',hi]⟩

theorem main : H1 → H2 → OMA.R_oeis_a389368_R1.H2 := by
  intro h1 h2 n _ _
  obtain ⟨i,hi⟩ := fromImage h1 h2 (a n) ⟨n,rfl⟩
  exact ⟨i+1,hi⟩

end OMA.R_oeis_a389368_R1_H2_R1
