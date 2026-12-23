import OMAReductions.R_oeis_a138220_R1

-- Credit: @TehCoesy
namespace OMA.R_oeis_a138220_R1_H2_R2

-- It suffices to find arbitrarily high levels with a prime power.
def H1 : Prop := ∀ B : ℕ, ∃ r k p e : ℕ, B ≤ r ∧ 0 < k ∧ p.Prime ∧ 0 < e ∧
    (30*k)^(2^r)+1 = p^e

-- A special case of the Lebesgue equation, independent of the level.
def H2 : Prop := ∀ x p e : ℕ, 0 < x → 30 ∣ x → p.Prime → 3 ≤ e → Odd e →
    x^2+1 ≠ p^e

lemma gap (x y : ℕ) (hx : 0 < x) : x^2+1 ≠ y^2 := by
  rcases le_or_gt y x with h | h
  · have := Nat.pow_le_pow_left h 2
    omega
  · have := Nat.pow_le_pow_left (show x+1 ≤ y from h) 2
    nlinarith

lemma multiple (k t : ℕ) (ht : 0 < t) : 30 ∣ (30*k)^t :=
  dvd_pow (dvd_mul_right 30 k) ht.ne'

theorem main : H1 → H2 → OMA.R_oeis_a138220_R1.H2 := by
  intro h1 h2 m hm
  obtain ⟨r,k,p,e,hr,hk,hp,he,eq⟩ := h1 m
  have hr0 : r-1+1 = r := by omega
  let x := (30*k)^(2^(r-1))
  have sqeq : x^2+1 = p^e := by
    dsimp [x]
    rw [← pow_mul,← pow_succ,hr0,eq]
  have hx : 0 < x := by dsimp [x]; positivity
  have one : e = 1 := by
    by_contra ne
    rcases Nat.even_or_odd e with even | odd
    · obtain ⟨j,rfl⟩ := even
      rw [pow_add p j j,← sq] at sqeq
      exact gap _ _ hx sqeq
    · have h3 : 3 ≤ e := by obtain ⟨j,hj⟩ := odd; omega
      exact h2 x p e hx (multiple _ _ (by positivity)) hp h3 odd sqeq
  obtain ⟨u,hu⟩ := multiple k (2^(r-m)) (by positivity)
  have pos : 0 < (30*k)^(2^(r-m)) := by positivity
  refine ⟨u,by omega,?_⟩
  rw [← hu,← pow_mul,← pow_add,Nat.sub_add_cancel hr,eq,one,pow_one]
  exact hp

end OMA.R_oeis_a138220_R1_H2_R2
