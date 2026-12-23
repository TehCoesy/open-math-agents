import OMAReductions.R_oeis_a368196_R1

-- Credit: @TehCoesy
namespace OMA.R_oeis_a368196_R1_H2_R2
open OMA.S_oeis_a368196

-- No prime gap computation is needed in this search.
def H1 : Prop := ∀ n : ℕ, 100 < n →
    ∃ k : ℕ, ((fun x : ℕ => x + x.primeCounting)^[k] n).Prime

-- Start at a prime gap. The next certificate may skip arbitrarily many
-- prime visits and the new prime need not be smaller than the old one.
def H2 : Prop := ∀ p : ℕ, 5 ≤ p → p.Prime → p - prevPrime p ≠ 2 →
    ∃ k : ℕ, let q := f^[k] (p - prevPrime p)
             5 ≤ q ∧ q.Prime ∧ q - prevPrime q < p - prevPrime p

lemma firstPrime (k n : ℕ) (hn : 100 < n)
    (h : ((fun x : ℕ => x + x.primeCounting)^[k] n).Prime) :
    ∃ i : ℕ, 5 ≤ f^[i] n ∧ (f^[i] n).Prime := by
  induction k generalizing n with
  | zero => exact ⟨0, show 5 ≤ n by omega,h⟩
  | succ k ih =>
    by_cases hp : n.Prime
    · exact ⟨0,show 5 ≤ n by omega,hp⟩
    rw [Function.iterate_succ_apply] at h
    obtain ⟨i,hi⟩ := ih (n + n.primeCounting) (by omega) h
    have eq : f n = n + n.primeCounting := by simp [f,hp,show n ≠ 2 by omega]
    exact ⟨i+1,by rw [Function.iterate_succ_apply,eq]; exact hi⟩

lemma gap (h : H2) (d p : ℕ) (hd : p - prevPrime p = d) (hp : 5 ≤ p)
    (prime : p.Prime) : ∃ k : ℕ, f^[k] p = 2 := by
  induction d using Nat.strong_induction_on generalizing p with
  | h d ih =>
    have eq : f p = p - prevPrime p := by simp [f,prime,show p ≠ 2 by omega]
    by_cases twin : p - prevPrime p = 2
    · exact ⟨1,eq.trans twin⟩
    obtain ⟨k,hk⟩ := h p hp prime twin
    dsimp only at hk
    obtain ⟨i,hi⟩ := ih _ (hk.2.2.trans_eq hd) _ rfl hk.1 hk.2.1
    exact ⟨i+k+1,by rw [Function.iterate_succ_apply,eq,Function.iterate_add_apply,hi]⟩

theorem main : H1 → H2 → OMA.R_oeis_a368196_R1.H2 := by
  intro h1 h2 n hn _
  obtain ⟨k,hk⟩ := h1 n hn
  obtain ⟨i,hi,hp⟩ := firstPrime k n hn hk
  obtain ⟨j,hj⟩ := gap h2 _ _ rfl hi hp
  exact ⟨j+i,by rw [Function.iterate_add_apply,hj]⟩

end OMA.R_oeis_a368196_R1_H2_R2
