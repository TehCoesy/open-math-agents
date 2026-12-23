import OMAReductions.R_oeis_a125973_R1

-- Credit: @TehCoesy
namespace OMA.R_oeis_a125973_R1_H2_R2

-- A sufficient search restricted to even bases.
def H1 : Prop := ∀ n : ℕ, 100 < n → ∀ B : ℕ,
    ∃ k p e : ℕ, B < k ∧ 2 ∣ k ∧ p.Prime ∧ 0 < e ∧ k^n + k^(n-1) - 1 = p^e

-- Only odd powers with base 3 modulo 4 need to be bounded.
def H2 : Prop := ∀ n : ℕ, 100 < n → ∃ B : ℕ, ∀ k y e : ℕ,
    2 ∣ k → y % 4 = 3 → 3 ≤ e → Odd e →
    (k+1)*k^(n-1) = y^e+1 → k ≤ B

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

theorem main : H1 → H2 → OMA.R_oeis_a125973_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨B,hB⟩ := h2 n hn
  obtain ⟨k,p,e,hk,even,hp,he,eq⟩ := h1 n hn B
  have kp : 0 < k := by omega
  have pos : 0 < k^n := by positivity
  have four (i : ℕ) (hi : 2 ≤ i) : 4 ∣ k^i :=
    (show 4 ∣ k^2 from pow_dvd_pow_of_dvd even 2).trans (pow_dvd_pow k hi)
  have a := four n (by omega)
  have b := four (n-1) (by omega)
  obtain ⟨odd,hp4⟩ := oddPower p e (by omega)
  by_cases one : e = 1
  · exact ⟨k,by rwa [eq,one,pow_one]⟩
  have h3 : 3 ≤ e := by obtain ⟨j,hj⟩ := odd; omega
  apply (hk.not_ge (hB k p e even hp4 h3 odd ?_)).elim
  rw [add_mul,one_mul,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ n)]
  omega

end OMA.R_oeis_a125973_R1_H2_R2
