import OMAReductions.R_oeis_a257480_R1

-- Credit: @TehCoesy
namespace OMA.R_oeis_a257480_R1_H2_R2
open OMA.S_oeis_a257480

def H1 : Prop := ∀ n : ℕ, 1 < n → n % 4 = 0 →
    ∃ k : ℕ, 0 < S^[k] n ∧ S^[k] n < n

def H2 : Prop := ∀ n : ℕ, n % 4 = 3 →
    ∃ k : ℕ, 0 < S^[k] n ∧ S^[k] n < n

lemma strip (x : ℕ) (hx : 0 < x) :
    4*x / 2^(4*x).factorization 2 = x / 2^x.factorization 2 := by
  have val : (4 : ℕ).factorization 2 = 2 := by
    rw [show 4 = 2*2 by rfl,Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply,Nat.prime_two.factorization_self]
  rw [Nat.factorization_mul (by decide) hx.ne',Finsupp.add_apply,val,pow_add]
  exact Nat.mul_div_mul_left _ _ (by decide : 0 < 4)

-- Theorem 2 of the OEIS entry.
lemma foldRow (m : ℕ) (hm : 0 < m) : S (4*m-2) = S m := by
  have eq : F (4*(4*m-2)-3) = F (4*m-3) := by
    unfold F
    rw [show 3*(4*(4*m-2)-3)+1 = 4*(3*(4*m-3)+1) by omega,strip _ (by omega)]
  simp only [S,eq]

lemma oneModFour (n : ℕ) (hn : n % 4 = 1) : S n = (3*n+1)/4 := by
  have eq : F (4*n-3) = 3*n-2 := by
    unfold F
    rw [show 3*(4*n-3)+1 = 4*(3*n-2) by omega,strip _ (by omega),
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 3*n-2),pow_zero,Nat.div_one]
  let t := (3*n-1)/2
  have ht : 1 + F (4*n-3) = 2*t := by rw [eq]; dsimp [t]; omega
  have val : (2*t).factorization 2 = 1 := by
    rw [Nat.factorization_mul (by decide) (show t ≠ 0 by dsimp [t]; omega),
      Finsupp.add_apply,Nat.prime_two.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ t by dsimp [t]; omega)]
  simp only [S,ht,val,pow_one]
  dsimp [t]
  omega

lemma reach (a : H1) (b : H2) (n : ℕ) (hn : 0 < n) :
    ∃ k : ℕ, S^[k] (S n) = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n = 1
    · subst n
      exact ⟨0,oneModFour 1 (by decide)⟩
    by_cases two : n % 4 = 2
    · let m := (n+2)/4
      have hm : 0 < m := by dsimp [m]; omega
      have eq : n = 4*m-2 := by dsimp [m]; omega
      rw [eq,foldRow m hm]
      exact ih m (by omega) hm
    have down : ∃ k : ℕ, 0 < S^[k] n ∧ S^[k] n < n := by
      by_cases zero : n % 4 = 0
      · exact a n (by omega) zero
      by_cases three : n % 4 = 3
      · exact b n three
      refine ⟨1,?_⟩
      change 0 < S n ∧ S n < n
      rw [oneModFour n (by omega)]
      omega
    obtain ⟨k,pos,lt⟩ := down
    obtain ⟨j,hj⟩ := ih _ lt pos
    refine ⟨j+k,?_⟩
    rw [Function.iterate_add_apply,← Function.iterate_succ_apply,Function.iterate_succ_apply',hj]

theorem main : H1 → H2 → OMA.R_oeis_a257480_R1.H2 := by
  intro a b n _ hn
  obtain ⟨k,hk⟩ := reach a b n hn
  exact ⟨k+1,hk⟩

end OMA.R_oeis_a257480_R1_H2_R2
