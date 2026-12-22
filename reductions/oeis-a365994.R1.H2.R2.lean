import OMAReductions.R_oeis_a365994_R1

-- Credit: @TehCoesy
namespace OMA.R_oeis_a365994_R1_H2_R2
open OMA.S_oeis_a365994

-- Bounded excess digit length over the number of steps.
def H1 : Prop := ∀ n : ℕ, 100 < n → ∃ C : ℕ, ∀ i : ℕ, step^[i] n ≤ C * 10^i

-- No infinite tail consisting exclusively of slow legal jumps.
def H2 : Prop := ∀ n : ℕ, 100 < n → ∀ i : ℕ, ∃ k : ℕ, i ≤ k ∧
    (succs (step^[k] n) = ∅ ∨ 11 * step^[k] n ≤ step^[k+1] n)

lemma growth (x : ℕ) (h : (succs x).Nonempty) : 10 * x ≤ step x := by
  have mem : step x ∈ succs x := by
    rw [step, dif_pos h]
    exact Finset.min'_mem _ _
  obtain ⟨d,hd,he⟩ := Finset.mem_image.mp mem
  have dvd := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
  have len : x / d < 10 ^ (Nat.digits 10 (x / d)).length :=
    Nat.lt_base_pow_length_digits' (b := 8)
  rw [← he, pow_succ]
  calc
    10 * x = 10 * (d * (x / d)) := by rw [Nat.mul_div_cancel' dvd]
    _ ≤ 10 * (d * 10 ^ (Nat.digits 10 (x / d)).length) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ len.le)
    _ ≤ _ := by rw [← mul_assoc d, mul_comm 10]; exact Nat.le_add_right _ _

theorem main : H1 → H2 → OMA.R_oeis_a365994_R1.H2 := by
  classical
  intro h1 h2 n hn _
  by_contra! never
  have bound := h1 n hn
  let C := Nat.find bound
  have top : ∀ i : ℕ, step^[i] n ≤ C * 10^i := Nat.find_spec bound
  have base : n ≤ C := by simpa using top 0
  have near : ¬ ∀ i : ℕ, step^[i] n ≤ (C - 1) * 10^i :=
    Nat.find_min bound (show C - 1 < C by omega)
  push Not at near
  obtain ⟨i,hi⟩ := near
  have persist (k : ℕ) (hk : i ≤ k) : (C - 1) * 10^k < step^[k] n := by
    induction k, hk using Nat.le_induction with
    | base => exact hi
    | succ k _ ih =>
      rw [pow_succ, ← mul_assoc, mul_comm _ 10, Function.iterate_succ_apply']
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ih (by decide : 0 < 10))
        (growth _ (never k))
  obtain ⟨k,hk,h⟩ := h2 n hn i
  have fast := h.resolve_left (never k).ne_empty
  have coef : C * 10 ≤ 11 * (C - 1) := by omega
  have bad : C * 10^(k+1) < 11 * step^[k] n := by
    rw [pow_succ, mul_comm (10^k), ← mul_assoc]
    apply lt_of_le_of_lt (Nat.mul_le_mul_right (10^k) coef)
    rw [mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (persist k hk) (by decide)
  exact (not_lt_of_ge (fast.trans (top (k+1)))) bad

end OMA.R_oeis_a365994_R1_H2_R2
