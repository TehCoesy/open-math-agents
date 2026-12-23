import OMAReductions.R_oeis_a214498_R1

-- Credit: @TehCoesy
namespace OMA.R_oeis_a214498_R1_H2_R2

def H1 : Prop := ∀ B : ℕ, ∃ r m p q e f : ℕ, B ≤ r ∧ 0 < m ∧ m+2 < 2^r ∧
    p.Prime ∧ q.Prime ∧ Odd e ∧ Odd f ∧ m*2^r = p^e+1 ∧ m*2^r+1 = q^f

-- Odd powering reflects both signs of unity modulo powers of two.
def H2 : Prop := ∀ r x e : ℕ, Odd e →
    (2^r ∣ x^e+1 → 2^r ∣ x+1) ∧ (2^r ∣ x^e-1 → 2^r ∣ x-1)

lemma small (m D p e : ℕ) (hm : m+2 < D) (hp : p.Prime) (ho : Odd e)
    (le : D ≤ p+1) (bound : p^e ≤ m*D+1) : e = 1 := by
  by_contra ne
  have ge : 2 ≤ e := by obtain ⟨j,hj⟩ := ho; omega
  have := Nat.pow_le_pow_right hp.pos ge
  nlinarith [Nat.mul_le_mul (show m+2 ≤ p by omega) le]

theorem main : H1 → H2 → OMA.R_oeis_a214498_R1.H2 := by
  intro a b n _ _
  obtain ⟨r,m,p,q,e,f,hr,hm,lt,hp,hq,he,hf,L,R⟩ := a (3^n+n)
  have dl := (b r p e he).1 (by rw [← L]; exact dvd_mul_left _ _)
  have dr := (b r q f hf).2 (by rw [← R,Nat.add_sub_cancel]; exact dvd_mul_left _ _)
  have lp := Nat.le_of_dvd (Nat.succ_pos p) dl
  have lq := Nat.le_of_dvd (show 0 < q-1 by have := hq.two_le; omega) dr
  have E := small m _ p e lt hp he lp (by omega)
  have F := small m _ q f lt hq hf (by omega) (by omega)
  let t := m*2^(r-n)
  have big : 3^n ≤ t := by
    have grow : r-n < 2^(r-n) := Nat.lt_two_pow_self
    exact le_trans (by omega : 3^n ≤ 2^(r-n)) (Nat.le_mul_of_pos_left _ hm)
  have eq : (3^n+(t-3^n))*2^n = m*2^r := by
    rw [Nat.add_sub_of_le big]
    dsimp [t]
    rw [mul_assoc,← pow_add,Nat.sub_add_cancel (show n ≤ r from le_trans (Nat.le_add_left _ _) hr)]
  exact ⟨t-3^n,by rw [eq,L,E,pow_one,Nat.add_sub_cancel]; exact hp,
    by rw [eq,R,F,pow_one]; exact hq⟩

end OMA.R_oeis_a214498_R1_H2_R2
