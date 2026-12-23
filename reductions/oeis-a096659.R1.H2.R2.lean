import OMAReductions.R_oeis_a096659_R1

-- Credit: @TehCoesy
namespace OMA.R_oeis_a096659_R1_H2_R2

-- Find a nonsquare of the form 1-4c at each odd prime.
def H1 : Prop := ∀ p : ℕ, p.Prime → 2 < p → ∃ c : ℕ, ∀ y : ℕ, ¬ p ∣ y^2+4*c-1

-- Dickson restricted to the translates of finite pronic prefixes.
def H2 : Prop := ∀ N : ℕ,
    (∀ p : ℕ, p.Prime → ∃ c : ℕ, ∀ t ≤ N, ¬ p ∣ t*(t+1)+c) →
    ∃ D : ℕ, ∀ t ≤ N, (t*(t+1)+D).Prime

lemma localChoice (h : H1) (p : ℕ) (hp : p.Prime) :
    ∃ c : ℕ, ∀ t : ℕ, ¬ p ∣ t*(t+1)+c := by
  by_cases two : p = 2
  · subst p
    refine ⟨1,fun t => ?_⟩
    have even : 2 ∣ t*(t+1) := by
      by_cases ht : 2 ∣ t
      · exact dvd_mul_of_dvd_left ht _
      exact dvd_mul_of_dvd_right (by omega) _
    omega
  obtain ⟨c,hc⟩ := h p hp (by have := hp.two_le; omega)
  refine ⟨c,fun t ht => hc (2*t+1) ?_⟩
  rw [show (2*t+1)^2+4*c = 4*(t*(t+1)+c)+1 by ring,Nat.add_sub_cancel]
  exact dvd_mul_of_dvd_right ht _

theorem main : H1 → H2 → OMA.R_oeis_a096659_R1.H2 := by
  intro a b n hn
  have localOK : ∀ p : ℕ, p.Prime → ∃ c : ℕ, ∀ t ≤ 2*n, ¬ p ∣ t*(t+1)+c := by
    intro p hp
    obtain ⟨c,hc⟩ := localChoice a p hp
    exact ⟨c,fun t _ => hc t⟩
  obtain ⟨D,hD⟩ := b (2*n) localOK
  let m := n-1
  refine ⟨m*(m+1)+D,fun x hx => ?_⟩
  have coeff : 2*n-1 = 2*m+1 := by dsimp [m]; omega
  rw [coeff,show x^2+(2*m+1)*x+(m*(m+1)+D) = (x+m)*(x+m+1)+D by ring]
  exact hD _ (by dsimp [m]; omega)

end OMA.R_oeis_a096659_R1_H2_R2
