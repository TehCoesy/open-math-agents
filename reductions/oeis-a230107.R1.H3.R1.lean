import OMAReductions.R_oeis_a230107_R1

-- Reduction oeis-a230107.R1.H3.R1 of step oeis-a230107.R1.H3
-- Credit: @TehCoesy

namespace OMA.R_oeis_a230107_R1_H3_R1

open OMA.S_oeis_a230107

-- Sample the reference orbit every six steps. Allow nine nonzero offsets.
def H1 : Prop := ∀ n : ℕ, n % 9 = 1 →
    ∃ i j d : ℕ, d ≤ 9 ∧ step^[i] n = step^[6*j] 1 + 9*d

-- A local improvement need not hit the reference orbit immediately.
def H2 : Prop := ∀ j d : ℕ, 0 < d → d ≤ 9 →
    ∃ i k e : ℕ, e < d ∧ step^[i] (step^[6*j] 1 + 9*d) = step^[6*k] 1 + 9*e

lemma residue (n : ℕ) : step n % 9 = (2 * (n % 9)) % 9 := by
  have h : n % 9 = (Nat.digits 10 n).sum % 9 := Nat.modEq_nine_digits_sum n
  unfold step
  rw [Nat.add_mod, ← h, two_mul]

lemma align (n : ℕ) (hn : ¬ 3 ∣ n) : ∃ i : ℕ, step^[i] n % 9 = 1 := by
  have r : n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 4 ∨ n % 9 = 8 ∨
      n % 9 = 7 ∨ n % 9 = 5 := by omega
  rcases r with h|h|h|h|h|h
  · exact ⟨0, h⟩
  · exact ⟨5, by change step (step (step (step (step n)))) % 9 = 1; simp only [residue, h]⟩
  · exact ⟨4, by change step (step (step (step n))) % 9 = 1; simp only [residue, h]⟩
  · exact ⟨3, by change step (step (step n)) % 9 = 1; simp only [residue, h]⟩
  · exact ⟨2, by change step (step n) % 9 = 1; simp only [residue, h]⟩
  · exact ⟨1, by change step n % 9 = 1; simp only [residue, h]⟩

lemma shrink (h : H2) (d : ℕ) (hd : d ≤ 9) (j : ℕ) :
    ∃ i k : ℕ, step^[i] (step^[6*j] 1 + 9*d) = step^[k] 1 := by
  induction d using Nat.strong_induction_on generalizing j with
  | h d ih =>
    by_cases hz : d = 0
    · subst d
      exact ⟨0, 6*j, rfl⟩
    obtain ⟨i,k,e,he,eq⟩ := h j d (by omega) hd
    obtain ⟨a,b,hab⟩ := ih e he (by omega) k
    exact ⟨a+i,b,by rw [Function.iterate_add_apply, eq, hab]⟩

theorem main : H1 → H2 → OMA.R_oeis_a230107_R1.H3 := by
  intro h1 h2 n _ hn
  obtain ⟨t,ht⟩ := align n hn
  obtain ⟨i,j,d,hd,eq⟩ := h1 _ ht
  obtain ⟨a,b,hab⟩ := shrink h2 d hd j
  exact ⟨a+i+t,b,by rw [Function.iterate_add_apply, Function.iterate_add_apply, eq, hab]⟩

end OMA.R_oeis_a230107_R1_H3_R1
