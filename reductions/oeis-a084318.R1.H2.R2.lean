import OMAReductions.R_oeis_a084318_R1

-- Credit: @TehCoesy
namespace OMA.R_oeis_a084318_R1_H2_R2
open OMA.S_oeis_a084318

-- No infinite strict growth of the number of distinct factors.
def H1 : Prop := ∀ n : ℕ, 100 < n → ∃ k : ℕ,
    (f (f^[k] n)).primeFactors.card ≤ (f^[k] n).primeFactors.card

-- At weak local minima either adjacent supports coincide later or
-- a later edge ends lower than the minimum and does not increase.
def H2 : Prop := ∀ x : ℕ, (∃ y, f y = x ∧ x.primeFactors.card ≤ y.primeFactors.card) →
    x.primeFactors.card ≤ (f x).primeFactors.card →
    ∃ k : ℕ, let y := f^[k] x
             y.primeFactors = (f y).primeFactors ∨
               ((f y).primeFactors.card < x.primeFactors.card ∧
                (f y).primeFactors.card ≤ y.primeFactors.card)

lemma fromEdge (h : H2) (r x : ℕ) (hx : x.primeFactors.card = r)
    (edge : ∃ y, f y = x ∧ x.primeFactors.card ≤ y.primeFactors.card) :
    ∃ k : ℕ, f (f^[k] x) = f^[k] x := by
  induction r using Nat.strong_induction_on generalizing x with
  | h r ih =>
    by_cases up : x.primeFactors.card ≤ (f x).primeFactors.card
    · obtain ⟨k,hk⟩ := h x edge up
      dsimp only at hk
      rcases hk with eq | ⟨lt,le⟩
      · have congr (u v : ℕ) (e : u.primeFactors = v.primeFactors) : f u = f v := by
          unfold f
          rw [e]
        exact ⟨k+1, by rw [Function.iterate_succ_apply']; exact (congr _ _ eq).symm⟩
      · obtain ⟨i,hi⟩ := ih _ (lt.trans_eq hx) _ rfl ⟨_,rfl,le⟩
        exact ⟨i+(k+1),by rw [Function.iterate_add_apply, Function.iterate_succ_apply']; exact hi⟩
    · have lt := lt_of_not_ge up
      obtain ⟨i,hi⟩ := ih _ (lt.trans_eq hx) _ rfl ⟨_,rfl,lt.le⟩
      exact ⟨i+1,by rw [Function.iterate_succ_apply]; exact hi⟩

theorem main : H1 → H2 → OMA.R_oeis_a084318_R1.H2 := by
  intro h1 h2 n hn _
  obtain ⟨k,hk⟩ := h1 n hn
  obtain ⟨i,hi⟩ := fromEdge h2 _ (f (f^[k] n)) rfl ⟨_, rfl, hk⟩
  exact ⟨i+(k+1),by rw [Function.iterate_add_apply, Function.iterate_succ_apply']; exact hi⟩

end OMA.R_oeis_a084318_R1_H2_R2
