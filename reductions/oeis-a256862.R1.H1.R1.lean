import OMAReductions.R_oeis_a256862_R1

-- Reduction oeis-a256862.R1.H1.R1 of step oeis-a256862.R1.H1
-- Credit: @TehCoesy

namespace OMA.R_oeis_a256862_R1_H1_R1

open OMA.S_oeis_a256862

-- Only starts without the immediate odd predecessor s-2 need a proximity test.
def H1 : Prop := ∀ s : ℕ, 1500 < s → Odd s → ¬ (3*s-4).Prime →
    ∃ i j d : ℕ, d ≤ 3 ∧ next^[i] s = next^[j] 1 + 2*d

-- Only the three translated reference sequences with offsets 2, 4, 6.
def H2 : Prop := ∀ j d : ℕ, 0 < d → d ≤ 3 →
    ∃ i k e : ℕ, e < d ∧ next^[i] (next^[j] 1 + 2*d) = next^[k] 1 + 2*e

lemma predecessor (s : ℕ) (hs : 1500 < s) (ho : Odd s) (hp : (3*s-4).Prime) :
    next (s-2) = s := by
  apply OMA.R_oeis_a256862_R1.next_eq (by omega)
  · rwa [show 2*(s-2)+s = 3*s-4 by omega]
  · intro z hz hzs h
    obtain ⟨m,hm⟩ := ho
    have := h.eq_two_or_odd
    omega

lemma shrink (h : H2) (d : ℕ) (hd : d ≤ 3) (j : ℕ) :
    ∃ i k : ℕ, next^[i] (next^[j] 1 + 2*d) = next^[k] 1 := by
  induction d using Nat.strong_induction_on generalizing j with
  | h d ih =>
    by_cases hz : d = 0
    · subst d
      exact ⟨0, j, rfl⟩
    obtain ⟨i,k,e,he,eq⟩ := h j d (by omega) hd
    obtain ⟨a,b,hab⟩ := ih e he (by omega) k
    exact ⟨a+i,b,by rw [Function.iterate_add_apply, eq, hab]⟩

theorem main : H1 → H2 → OMA.R_oeis_a256862_R1.H1 := by
  intro h1 h2 s hs ho
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases hp : (3*s-4).Prime
    · have prev : ∃ i j : ℕ, next^[i] (s-2) = next^[j] 1 := by
        by_cases big : 1500 < s-2
        · apply ih (s-2) (by omega) big
          obtain ⟨m,hm⟩ := ho
          exact ⟨m-1, by omega⟩
        · exact OMA.R_oeis_a256862_R1.finite _ (by omega) (by omega)
      obtain ⟨i,j,hij⟩ := prev
      cases i with
      | zero =>
        change s-2 = next^[j] 1 at hij
        exact ⟨0,j+1,by rw [Function.iterate_succ_apply', ← hij, predecessor s hs ho hp]; rfl⟩
      | succ i =>
        rw [Function.iterate_succ_apply, predecessor s hs ho hp] at hij
        exact ⟨i,j,hij⟩
    · obtain ⟨i,j,d,hd,eq⟩ := h1 s hs ho hp
      obtain ⟨a,b,hab⟩ := shrink h2 d hd j
      exact ⟨a+i,b,by rw [Function.iterate_add_apply, eq, hab]⟩

end OMA.R_oeis_a256862_R1_H1_R1
