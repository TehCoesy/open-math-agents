import OMAReductions.R_oeis_a283450_R1

-- Credit: @TehCoesy
namespace OMA.R_oeis_a283450_R1_H2_R2

-- Restrict to primes for which 1-n is a quadratic nonresidue.
def H1 : Prop := ∀ n : ℕ, 100 < n → ∀ B : ℕ, ∃ p q e : ℕ, B < p ∧ p.Prime ∧
    (∀ x : ℕ, ¬ p ∣ x^2+n-1) ∧ q.Prime ∧ 0 < e ∧ n*(p^n-1)+1 = q^e

-- A generalized exponential equation with no primality condition on y.
def H2 : Prop := ∀ n : ℕ, 100 < n → ∃ B : ℕ, ∀ p y e : ℕ, p.Prime →
    3 ≤ e → Odd e → y^e + (n-1) = n*p^n → p ≤ B

lemma balance (n p z : ℕ) (hn : 100 < n) (hp : p.Prime)
    (eq : n*(p^n-1)+1 = z) : z + (n-1) = n*p^n := by
  have pos : 0 < p^n := pow_pos hp.pos _
  have split : n*(p^n-1)+n = n*p^n := by
    rw [← Nat.mul_succ,show (p^n-1).succ = p^n by omega]
  omega

theorem main : H1 → H2 → OMA.R_oeis_a283450_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨B,hB⟩ := h2 n hn
  obtain ⟨p,q,e,big,hp,filter,hq,he,eq⟩ := h1 n hn B
  have bal := balance n p _ hn hp eq
  refine ⟨p,hp,?_⟩
  by_cases one : e = 1
  · rwa [eq,one,pow_one]
  rcases Nat.even_or_odd e with even | odd
  · obtain ⟨j,rfl⟩ := even
    rw [pow_add q j j,← sq] at bal
    apply (filter (q^j) ?_).elim
    rw [show (q^j)^2+n-1 = n*p^n by omega]
    exact dvd_mul_of_dvd_right (dvd_pow (dvd_refl p) (by omega)) n
  · have three : 3 ≤ e := by obtain ⟨j,hj⟩ := odd; omega
    exact (big.not_ge (hB p q e hp three odd bal)).elim

end OMA.R_oeis_a283450_R1_H2_R2
