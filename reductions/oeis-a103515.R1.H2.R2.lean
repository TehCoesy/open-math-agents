import OMAReductions.R_oeis_a103515_R1

-- Credit: @TehCoesy
namespace OMA.R_oeis_a103515_R1_H2_R2

-- Search beyond the size of the primorial, allowing arbitrary prime powers.
def H1 : Prop := ∀ k : ℕ, 10 < k →
    let P := primorial (Nat.nth Nat.Prime (k-1))
    ∃ n p e : ℕ, 2 ≤ n ∧ P+1 < 2^n ∧ p.Prime ∧ 0 < e ∧ P*2^n = p^e+1

-- Binary divisibility for odd exponents, independent of the primorial.
def H2 : Prop := ∀ p e n : ℕ, p % 4 = 3 → Odd e → 2^n ∣ p^e+1 → 2^n ∣ p+1

lemma oddPower (p e : ℕ) (h : p^e % 4 = 3) : Odd e ∧ p % 4 = 3 := by
  have sqmod (x : ℕ) : x^2 % 4 = 0 ∨ x^2 % 4 = 1 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt x (by decide : 0 < 4)
    interval_cases x % 4 <;> decide
  rcases Nat.even_or_odd e with even | odd
  · obtain ⟨j,rfl⟩ := even
    rw [pow_add,← sq] at h
    have := sqmod (p^j)
    omega
  refine ⟨odd,?_⟩
  obtain ⟨j,rfl⟩ := odd
  rw [pow_succ,two_mul,pow_add,← sq,Nat.mul_mod] at h
  rcases sqmod (p^j) with hz | ho
  · simp [hz] at h
  · simpa [ho] using h

lemma high (h : H2) (P n p e : ℕ) (hn : 2 ≤ n) (big : P+1 < 2^n)
    (hp : p.Prime) (he : 0 < e) (eq : P*2^n = p^e+1) : e = 1 := by
  have dv : 2^n ∣ p^e+1 := by rw [← eq]; exact dvd_mul_left _ _
  have four : 4 ∣ p^e+1 := (show 4 ∣ 2^n from pow_dvd_pow 2 hn).trans dv
  obtain ⟨ho,hm⟩ := oddPower p e (by omega)
  have le := Nat.le_of_dvd (Nat.succ_pos p) (h p e n hm ho dv)
  by_contra ne
  have sq := Nat.pow_le_pow_right hp.pos (show 2 ≤ e by omega)
  have prod := Nat.mul_le_mul (show P+1 ≤ p by omega) le
  nlinarith

theorem main : H1 → H2 → OMA.R_oeis_a103515_R1.H2 := by
  intro h1 h2 k hk
  obtain ⟨n,p,e,hn,big,hp,he,eq⟩ := h1 k hk
  have one := high h2 _ n p e hn big hp he eq
  exact ⟨n,by rw [eq,one,pow_one,Nat.add_sub_cancel]; exact hp⟩

end OMA.R_oeis_a103515_R1_H2_R2
