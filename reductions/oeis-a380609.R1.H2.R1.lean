import OMAReductions.R_oeis_a380609_R1

-- Reduction oeis-a380609.R1.H2.R1 of step oeis-a380609.R1.H2
-- Credit: @TehCoesy

namespace OMA.R_oeis_a380609_R1_H2_R1

open OMA.S_oeis_a380609

-- After a drop to q, only a prime rebound can obstruct induction.
-- Separate rebounds crossing the old height from those below it.
def H1 : Prop := ∀ p : ℕ, p.Prime → ¬ (2*p+1).Prime →
    let q := f p
    (2*q+1).Prime → p ≤ 2*q+1 → ∃ k : ℕ, let r := f^[k] q
      r = 3 ∨ (r.Prime ∧ r < p ∧ ¬ (2*r+1).Prime)

def H2 : Prop := ∀ p : ℕ, p.Prime → ¬ (2*p+1).Prime →
    let q := f p
    (2*q+1).Prime → 2*q+1 < p → ∃ k : ℕ, let r := f^[k] q
      r = 3 ∨ (r.Prime ∧ r < p ∧ ¬ (2*r+1).Prime)

lemma dropPrime (p : ℕ) (hp : p.Prime) (hc : ¬ (2*p+1).Prime) :
    (f p).Prime ∧ f p < p := by
  have h := hp.two_le
  have ne := Nat.nonempty_primeFactors.mpr (show 1 < 2*p+1 by omega)
  have mem : f p ∈ (2*p+1).primeFactors := by
    simpa [f,gpf] using Finset.sup_mem_of_nonempty (f := id) ne
  obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp mem
  refine ⟨prime,?_⟩
  obtain ⟨m,hm⟩ := dvd
  have big : 3 ≤ m := by
    by_contra! small
    interval_cases m
    · rw [mul_zero] at hm; omega
    · rw [mul_one] at hm; exact hc (hm.symm ▸ prime)
    · omega
  have := Nat.mul_le_mul_left (f p) big
  omega

theorem main : H1 → H2 → OMA.R_oeis_a380609_R1.H2 := by
  intro a b p hp hc
  induction p using Nat.strong_induction_on with
  | h p ih =>
    obtain ⟨prime,lt⟩ := dropPrime p hp hc
    suffices ∃ k : ℕ, f^[k] (f p) = 3 by
      obtain ⟨k,hk⟩ := this
      exact ⟨k+1,hk⟩
    by_cases rebound : (2*f p+1).Prime
    · have cert : ∃ k : ℕ, let r := f^[k] (f p);
                            r = 3 ∨ (r.Prime ∧ r < p ∧ ¬ (2*r+1).Prime) := by
        rcases le_or_gt p (2*f p+1) with hi | lo
        · exact a p hp hc rebound hi
        · exact b p hp hc rebound lo
      obtain ⟨k,hk⟩ := cert
      dsimp only at hk
      rcases hk with hit | ⟨pr,sm,comp⟩
      · exact ⟨k,hit⟩
      obtain ⟨j,hj⟩ := ih _ sm pr comp
      exact ⟨j+k,by rw [Function.iterate_add_apply,hj]⟩
    · exact ih _ lt prime rebound

end OMA.R_oeis_a380609_R1_H2_R1
