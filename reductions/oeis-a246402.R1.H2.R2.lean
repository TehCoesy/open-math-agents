import OMAReductions.R_oeis_a246402_R1

-- Credit: @TehCoesy
namespace OMA.R_oeis_a246402_R1_H2_R2

def H1 : Prop := ∀ n : ℕ, 50 < n → 4 ∣ n →
    ∃ k p e : ℕ, 1 ≤ k ∧ p.Prime ∧ 0 < e ∧ 2*(k*n)^n-1 = p^e

def H2 : Prop := ∀ n : ℕ, 50 < n → ∃ B : ℕ, ∀ k y e : ℕ, 4 ∣ k →
    3 ≤ e → Odd e → 2*(k*n)^n-1 = y^e → k ≤ B

lemma noSquare (x y : ℕ) (hx : 0 < x) (even : 2 ∣ x) : 2*x-1 ≠ y^2 := by
  have mod : y^2 % 4 = 0 ∨ y^2 % 4 = 1 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt y (by decide : 0 < 4)
    interval_cases y % 4 <;> decide
  omega

theorem main : H1 → H2 → OMA.R_oeis_a246402_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨B,hB⟩ := h2 n hn
  let t := 4*(B+1)
  have ht : 4 ∣ t := dvd_mul_right _ _
  have pos : 0 < t := by dsimp [t]; omega
  obtain ⟨k,p,e,hk,hp,he,eq⟩ := h1 (t*n) (by dsimp [t]; nlinarith) (ht.trans (dvd_mul_right _ _))
  have div : t*n ∣ (k*(t*n))^t := dvd_pow (dvd_mul_left _ _) pos.ne'
  obtain ⟨u,hu⟩ := div
  have up : 0 < (k*(t*n))^t := by positivity
  have u1 : 1 ≤ u := by
    by_contra! h
    rw [hu,show u = 0 by omega,mul_zero] at up
    omega
  let K := t*u
  have big : B < K := lt_of_lt_of_le (by dsimp [t]; omega : B < t) (Nat.le_mul_of_pos_right _ u1)
  have four : 4 ∣ K := ht.trans (dvd_mul_right _ _)
  have lift : (k*(t*n))^t = K*n := by rw [hu]; dsimp [K]; ring
  rw [pow_mul,lift] at eq
  refine ⟨K,by omega,?_⟩
  by_cases one : e = 1
  · rwa [eq,one,pow_one]
  rcases Nat.even_or_odd e with even | odd
  · obtain ⟨j,rfl⟩ := even
    rw [pow_add p j j,← sq] at eq
    have dv : 2 ∣ (K*n)^n := dvd_pow (dvd_mul_of_dvd_left (by omega : 2 ∣ K) _) (by omega)
    exact (noSquare _ _ (by positivity : 0 < (K*n)^n) dv eq).elim
  · have h3 : 3 ≤ e := by obtain ⟨j,hj⟩ := odd; omega
    exact (big.not_ge (hB _ p e four h3 odd eq)).elim

end OMA.R_oeis_a246402_R1_H2_R2
