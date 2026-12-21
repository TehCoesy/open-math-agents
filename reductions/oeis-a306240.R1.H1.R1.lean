import OMAReductions.R_oeis_a306240_R1
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Reduction oeis-a306240.R1.H1.R1 of step oeis-a306240.R1.H1
-- Credit: @TehCoesy

namespace OMA.R_oeis_a306240_R1_H1_R1

open OMA.S_oeis_a306240

-- Only the cube and one of three shifts remain to be chosen. The bound
-- before subtraction prevents a spurious certificate with zero remainder.
def H1 : Prop := ∀ n : ℕ, n % 2 = 0 →
    ∃ x y : ℕ, x ≤ 2 ∧ x^9 + y^3 ≤ n ∧
      ∀ p ∈ (4*(n-(x^9+y^3))+2).primeFactors, p % 4 = 3 →
        Even (padicValNat p (4*(n-(x^9+y^3))+2))

def H2 : Prop := ∀ n : ℕ, n % 2 = 1 →
    ∃ x y : ℕ, x ≤ 2 ∧ x^9 + y^3 ≤ n ∧
      ∀ p ∈ (4*(n-(x^9+y^3))+2).primeFactors, p % 4 = 3 →
        Even (padicValNat p (4*(n-(x^9+y^3))+2))

lemma map_pos (l : List ℕ) (f : ℕ → ℕ) :
    0 < (l.map f).sum ↔ ∃ i ∈ l, 0 < f i := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

lemma counted (n : ℕ) :
    0 < representationCount n ↔ ∃ x y z w : ℕ, x ≤ 2 ∧ z ≤ w ∧
      x^9 + y^3 + z*(z+1) + w*(w+1) = n := by
  simp only [representationCount, map_pos, List.mem_range, List.countP_pos_iff,
    decide_eq_true_eq]
  constructor
  · rintro ⟨x,hx,y,_,w,_,z,hz,h⟩
    exact ⟨x,y,z,w,by omega,by omega,h⟩
  · rintro ⟨x,y,z,w,hx,hz,h⟩
    have hy : y*y ≤ y^3 := by
      cases y with
      | zero => decide
      | succ y => rw [pow_succ, sq]; exact Nat.le_mul_of_pos_right _ (by omega)
    refine ⟨x,by omega,y,Nat.lt_succ_of_le (Nat.le_sqrt.mpr ?_),w,
      Nat.lt_succ_of_le (Nat.le_sqrt.mpr ?_),z,by omega,h⟩
    · omega
    · rw [← h]
      exact le_trans (Nat.mul_le_mul_left w (Nat.le_succ w)) (Nat.le_add_left _ _)

lemma mod_four (a : ℕ) : a^2 % 4 = a % 2 := by
  have h : ∀ i : Fin 4, i.val^2 % 4 = i.val % 2 := by decide
  rw [Nat.pow_mod]
  exact (h ⟨a%4, by omega⟩).trans (show a%4%2 = a%2 by omega)

lemma products (r : ℕ) :
    (∃ z w : ℕ, z ≤ w ∧ r = z*(z+1) + w*(w+1)) ↔
    ∀ p ∈ (4*r+2).primeFactors, p % 4 = 3 → Even (padicValNat p (4*r+2)) := by
  rw [← Nat.eq_sq_add_sq_iff]
  constructor
  · rintro ⟨z,w,_,rfl⟩
    exact ⟨2*z+1,2*w+1,by ring⟩
  · rintro ⟨a,b,h⟩
    have ha := mod_four a
    have hb := mod_four b
    obtain ⟨z,hz⟩ : ∃ z, a = 2*z+1 := ⟨a/2, by omega⟩
    obtain ⟨w,hw⟩ : ∃ w, b = 2*w+1 := ⟨b/2, by omega⟩
    rw [hz,hw] at h
    have he : r = z*(z+1)+w*(w+1) := by nlinarith
    rcases le_total z w with hl | hl
    · exact ⟨z,w,hl,he⟩
    · exact ⟨w,z,hl,he.trans (add_comm _ _)⟩

lemma criterion (n : ℕ) : 0 < representationCount n ↔
    ∃ x y : ℕ, x ≤ 2 ∧ x^9 + y^3 ≤ n ∧
      ∀ p ∈ (4*(n-(x^9+y^3))+2).primeFactors, p % 4 = 3 →
        Even (padicValNat p (4*(n-(x^9+y^3))+2)) := by
  rw [counted]
  constructor
  · rintro ⟨x,y,z,w,hx,hz,h⟩
    exact ⟨x,y,hx,by omega,(products _).mp ⟨z,w,hz,by omega⟩⟩
  · rintro ⟨x,y,hx,hle,he⟩
    obtain ⟨z,w,hz,h⟩ := (products _).mpr he
    exact ⟨x,y,z,w,hx,hz,by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a306240_R1.H1 := by
  intro he ho n
  apply (criterion n).mpr
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a306240_R1_H1_R1
