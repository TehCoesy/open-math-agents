import OMAReductions.R_oeis_a340420_R1

-- Credit: @TehCoesy
namespace OMA.R_oeis_a340420_R1_H2_R3
open OMA.S_oeis_a340420

-- Only adjacent prime visits p, q with q = (3p+1)/2 can obstruct descent.
-- In the first branch both following halvings are guaranteed.
def H1 : Prop := ∀ p q : ℕ, 1 < p → p.Prime → p % 4 = 3 →
    2*q = 3*p+1 → q.Prime → q % 4 = 1 →
    ∃ k : ℕ, 0 < step^[k] ((3*q+1)/4) ∧ step^[k] ((3*q+1)/4) < p

def H2 : Prop := ∀ p q : ℕ, 1 < p → p.Prime → p % 4 = 3 →
    2*q = 3*p+1 → q.Prime → q % 4 = 3 →
    ∃ k : ℕ, 0 < step^[k] ((3*q+1)/2) ∧ step^[k] ((3*q+1)/2) < p

lemma two (p : ℕ) (hp : p.Prime) (ho : p % 2 ≠ 0) :
    step^[2] p = (3*p+1)/2 := by
  change step (step p) = _
  have e : step p = 3*p+1 := by simp [step,ho,hp]
  rw [e,step,if_pos (by omega)]

lemma descent (a : H1) (b : H2) (p : ℕ) (h : 1 < p) :
    ∃ k : ℕ, 0 < step^[k] p ∧ step^[k] p < p := by
  by_cases ev : p % 2 = 0
  · refine ⟨1, ?_⟩
    change 0 < step p ∧ step p < p
    rw [step,if_pos ev]
    omega
  by_cases hp : p.Prime
  · let q := (3*p+1)/2
    have eq : step^[2] p = q := two p hp ev
    have hq : 2*q = 3*p+1 := by dsimp [q]; omega
    by_cases evenq : q % 2 = 0
    · refine ⟨3, ?_⟩
      rw [show step^[3] p = step q from congrArg step eq,step,if_pos evenq]
      omega
    by_cases primeq : q.Prime
    · have eq4 : step^[4] p = (3*q+1)/2 := by
        rw [show 4 = 2+2 by rfl,Function.iterate_add_apply,eq,two q primeq evenq]
      by_cases one : q % 4 = 1
      · obtain ⟨k,hk⟩ := a p q h hp (by omega) hq primeq one
        have eq5 : step^[5] p = (3*q+1)/4 := by
          change step (step^[4] p) = _
          rw [eq4,step,if_pos (by omega)]
          omega
        exact ⟨k+5,by rw [Function.iterate_add_apply,eq5]; exact hk⟩
      · obtain ⟨k,hk⟩ := b p q h hp (by omega) hq primeq (by omega)
        exact ⟨k+4,by rw [Function.iterate_add_apply,eq4]; exact hk⟩
    · have e : step q = q-1 := by simp [step,evenq,primeq]
      refine ⟨4, ?_⟩
      change 0 < step (step (step^[2] p)) ∧ step (step (step^[2] p)) < p
      rw [eq,e,step,if_pos (by omega)]
      omega
  · have e : step p = p-1 := by simp [step,ev,hp]
    exact ⟨1,by change 0 < step p ∧ step p < p; rw [e]; omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a340420_R1.H2 := by
  intro a b n cutoff hn
  clear cutoff
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases eq : n = 1
    · exact ⟨0,eq⟩
    obtain ⟨k,hk,lt⟩ := descent a b n (by omega)
    obtain ⟨i,hi⟩ := ih _ lt hk
    exact ⟨i+k,by rw [Function.iterate_add_apply,hi]⟩

end OMA.R_oeis_a340420_R1_H2_R3
