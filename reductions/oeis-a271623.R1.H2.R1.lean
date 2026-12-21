import OMAReductions.R_oeis_a271623_R1
import Mathlib.Tactic.Ring

-- Reduction oeis-a271623.R1.H2.R1 of step oeis-a271623.R1.H2
-- Credit: @TehCoesy

namespace OMA.R_oeis_a271623_R1_H2_R1

open OMA.S_oeis_a271623

-- Count inputs, not outputs, of the first 7*k transitions.
-- Only one of the two lower bounds needs to hold eventually.
def H1 : Prop := ∀ B : ℕ, ∃ k ≥ B,
  k ≤ (List.range (7*k)).countP (fun i => term i % 4 == 1)

def H2 : Prop := ∃ B : ℕ, ∀ k ≥ B,
  k ≤ (List.range (7*k)).countP (fun i => term i % 4 == 3)

lemma growth (n : ℕ) :
    7 * 14 ^ ((List.range n).countP (fun i => term i % 4 == 1) +
      (List.range n).countP (fun i => term i % 4 == 3)) ≤ 2^n * term n := by
  induction n with
  | zero => simp [term]
  | succ n ih =>
    rw [List.range_succ, List.countP_append, List.countP_append, pow_succ, term]
    have cases4 : term n % 4 = 0 ∨ term n % 4 = 1 ∨
        term n % 4 = 2 ∨ term n % 4 = 3 := by omega
    rcases cases4 with h | h | h | h
    · have he : term n % 2 ≠ 1 := by omega
      simp [h,he]
      rw [mul_assoc, show 2*(term n/2) = term n by omega]
      exact ih
    · have ho : term n % 2 = 1 := by omega
      simp [h,ho]
      rw [show ∀ a b : ℕ, a+1+b = a+b+1 by intros; omega, pow_succ]
      calc
        _ = 7 * 14 ^ _ * 14 := (mul_assoc _ _ _).symm
        _ ≤ 2^n * term n * 14 := Nat.mul_le_mul_right _ ih
        _ ≤ _ := by rw [show 2^n*2*(7*term n+1) = 2^n*term n*14+2^n*2 by ring]; omega
    · have he : term n % 2 ≠ 1 := by omega
      simp [h,he]
      rw [mul_assoc, show 2*(term n/2) = term n by omega]
      exact ih
    · have ho : term n % 2 = 1 := by omega
      simp [h,ho]
      rw [← Nat.add_assoc, pow_succ]
      calc
        _ = 7 * 14 ^ _ * 14 := (mul_assoc _ _ _).symm
        _ ≤ 2^n * term n * 14 := Nat.mul_le_mul_right _ ih
        _ ≤ _ := by rw [show 2^n*2*(7*term n+1) = 2^n*term n*14+2^n*2 by ring]; omega

lemma margin (k : ℕ) : 2^(7*k) * (k+2) ≤ 7 * 14^(k+k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.mul_succ 7 k, pow_add 2, show k+1+(k+1) = k+k+2 by omega, pow_add 14]
    calc
      _ = 2^(7*k) * (128*(k+1+2)) := by ring
      _ ≤ 2^(7*k) * ((k+2)*196) := Nat.mul_le_mul_left _ (by omega)
      _ = 2^(7*k) * (k+2) * 196 := by ring
      _ ≤ 7 * 14^(k+k) * 196 := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

lemma repeated {j k : ℕ} (h : term k = term j) (d : ℕ) :
    term (k+d) = term (j+d) := by
  induction d with
  | zero => exact h
  | succ d ih => rw [← Nat.add_assoc, ← Nat.add_assoc, term, term, ih]

lemma bounded {j k : ℕ} (hlt : j < k) (h : term k = term j) :
    ∃ B, ∀ i, term i ≤ B := by
  let B := ((List.range k).map term).sum
  have aux : ∀ l : List ℕ, ∀ x ∈ l, x ≤ l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro x hx
      rw [List.sum_cons]
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact le_trans (ih x hx) (Nat.le_add_left _ _)
  refine ⟨B, ?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < k
    · exact aux _ _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
    have he := repeated h (i-k)
    rw [show k+(i-k) = i by omega] at he
    rw [he]
    exact ih _ (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a271623_R1.H2 := by
  intro h₁ h₂ j k _ hj h
  obtain ⟨B,hB⟩ := bounded hj h
  obtain ⟨N,hN⟩ := h₂
  obtain ⟨m,hm,hfirst⟩ := h₁ (B+N)
  have hboth := Nat.add_le_add hfirst (hN m (by omega))
  have hg := (margin m).trans ((Nat.mul_le_mul_left 7
    (Nat.pow_le_pow_right (by decide : 0 < 14) hboth)).trans (growth (7*m)))
  have ht := Nat.le_of_mul_le_mul_left hg (by exact Nat.pow_pos (by decide))
  have := hB (7*m)
  omega

end OMA.R_oeis_a271623_R1_H2_R1
