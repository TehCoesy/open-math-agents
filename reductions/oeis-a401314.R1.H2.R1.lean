import OMAReductions.R_oeis_a401314_R1

-- Reduction oeis-a401314.R1.H2.R1 of step oeis-a401314.R1.H2
-- Credit: @TehCoesy

namespace OMA.R_oeis_a401314_R1_H2_R1

open OMA.S_oeis_a401314

-- After three steps from 4a+2 the doubled state is 9n+4.
def H1 : Prop := ∀ n : ℕ, n % 4 = 2 →
    ∃ k m : ℕ, m < n ∧ step^[k] (9*n+4) = 2*m

-- After two steps from 8a+7 the doubled state is 3n+1.
def H2 : Prop := ∀ n : ℕ, n % 8 = 7 →
    ∃ k m : ℕ, m < n ∧ step^[k] (3*n+1) = 2*m

lemma oddStep (n : ℕ) (h : n % 2 = 1) : step (2*n) = (2*n-2)/4 := by
  rw [step,if_neg (by omega),if_neg (by omega)]

lemma oddPair (n : ℕ) (h : n % 4 = 3) : step^[2] (2*n) = 3*n+1 := by
  change step (step (2*n)) = _
  rw [oddStep n (by omega),step,if_pos (by omega)]
  omega

lemma compress (a : H1) (b : H2) (n : ℕ) (hn : 1 < n) :
    ∃ k m : ℕ, m < n ∧ step^[k] (2*n) = 2*m := by
  by_cases ev : n % 2 = 0
  · have one : step (2*n) = 2*(3*n+1) := by
      rw [step,if_neg (by omega),if_pos (by omega)]
      omega
    by_cases four : n % 4 = 0
    · refine ⟨2,3*n/4,by omega,?_⟩
      change step (step (2*n)) = _
      rw [one,oddStep _ (by omega)]
      omega
    have three : step^[3] (2*n) = 9*n+4 := by
      change step^[2] (step (2*n)) = _
      rw [one,oddPair _ (by omega)]
      omega
    obtain ⟨k,m,lt,eq⟩ := a n (by omega)
    exact ⟨k+3,m,lt,by rw [Function.iterate_add_apply,three,eq]⟩
  by_cases one : n % 4 = 1
  · exact ⟨1,n/4,by omega,by change step (2*n) = _; rw [oddStep n (by omega)]; omega⟩
  have pair := oddPair n (by omega)
  by_cases seven : n % 8 = 7
  · obtain ⟨k,m,lt,eq⟩ := b n seven
    exact ⟨k+2,m,lt,by rw [Function.iterate_add_apply,pair,eq]⟩
  refine ⟨3,(3*n-1)/8,by omega,?_⟩
  change step (step^[2] (2*n)) = _
  rw [pair,step,if_neg (by omega),if_neg (by omega)]
  omega

theorem main : H1 → H2 → OMA.R_oeis_a401314_R1.H2 := by
  intro a b n cutoff
  clear cutoff
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : 1 < n
    · obtain ⟨k,m,lt,eq⟩ := compress a b n h
      obtain ⟨i,hi⟩ := ih m lt
      exact ⟨i+k,by rw [Function.iterate_add_apply,eq,hi]⟩
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact ⟨1,rfl⟩
    · exact ⟨0,rfl⟩

end OMA.R_oeis_a401314_R1_H2_R1
