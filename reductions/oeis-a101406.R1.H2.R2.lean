import OMAReductions.R_oeis_a101406_R1

-- Credit: @TehCoesy
namespace OMA.R_oeis_a101406_R1_H2_R2

-- The same exponent range, allowing arbitrary positive prime powers.
def H1 : Prop := ∀ n : ℕ, 100 < n → ∃ k p e : ℕ, 2 ≤ k ∧ p.Prime ∧ 0 < e ∧
    k^n * (k^n-1) - 1 = p^e

-- A bound for the input of an odd perfect power, uniform in its exponent.
def H2 : Prop := ∀ n : ℕ, 100 < n → ∃ B : ℕ, ∀ k y e : ℕ,
    2 ≤ k → 3 ≤ e → Odd e → k^n * (k^n-1) - 1 = y^e → k ≤ B

lemma gap (x y : ℕ) (h : 2 < x) : x*(x-1)-1 ≠ y^2 := by
  have pos : 1 ≤ x*(x-1) := Nat.mul_pos (by omega) (by omega)
  have he := Nat.sub_add_cancel pos
  have hx : x-1+1 = x := by omega
  by_cases lt : y < x
  · have le : y^2 ≤ (x-1)^2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith
  · have le : x^2 ≤ y^2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith

theorem main : H1 → H2 → OMA.R_oeis_a101406_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨B,hB⟩ := h2 n hn
  let t := B+2
  obtain ⟨k,p,e,hk,hp,he,eq⟩ := h1 (t*n) (by dsimp [t]; nlinarith)
  rw [pow_mul] at eq
  have grow (i : ℕ) : i < k^i :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hk i)
  have big : B < k^t := lt_trans (by dsimp [t]; omega : B < t) (grow t)
  have base : 2 ≤ k^t := le_trans (by dsimp [t]; omega : 2 ≤ t) (grow t).le
  have large : 2 < (k^t)^n := by
    rw [← pow_mul]
    exact lt_trans (by dsimp [t]; nlinarith : 2 < t*n) (grow _)
  refine ⟨k^t, ?_⟩
  by_cases one : e = 1
  · rwa [eq,one,pow_one]
  rcases Nat.even_or_odd e with even | odd
  · obtain ⟨j,rfl⟩ := even
    rw [pow_add p j j,← sq] at eq
    exact (gap _ _ large eq).elim
  · have three : 3 ≤ e := by obtain ⟨j,hj⟩ := odd; omega
    exact (big.not_ge (hB _ p e base three odd eq)).elim

end OMA.R_oeis_a101406_R1_H2_R2
