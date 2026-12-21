import OMAReductions.R_oeis_a189025_R1
import Mathlib.Data.Nat.Sqrt

-- Reduction oeis-a189025.R1.H2.R1 of step oeis-a189025.R1.H2
-- Credit: @TehCoesy

namespace OMA.R_oeis_a189025_R1_H2_R1

-- No prime is required in either half-interval a priori. Only when
-- a half is empty do we need to bound the gap crossing its right end.
def H1 : Prop := ∀ k : ℕ, 2 ≤ k →
    (¬ ∃ p : ℕ, p.Prime ∧ k^2 ≤ p+k ∧ p ≤ k^2) →
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ k^2 ∧ k^2 < b ∧ b ≤ a+2*k+1

def H2 : Prop := ∀ k : ℕ, 2 ≤ k →
    (¬ ∃ p : ℕ, p.Prime ∧ k^2 ≤ p ∧ p ≤ k^2+k) →
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ k^2+k ∧ k^2+k < b ∧ b ≤ a+2*k+2

-- An odd index strictly below an odd prime is at least two steps below it.
lemma bridge (n k t c : ℕ) (hn : Odd n) (ht : 2 ≤ t) (htn : t ≤ n)
    (hmax : n ≤ t+2*k+c-2) (hk : 2 ≤ k)
    (pair : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ t ∧ t < b ∧ b ≤ a+2*k+c) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ n+2 ≤ p+2*k+c := by
  obtain ⟨a,b,ha,hb,hat,htb,hab⟩ := pair
  by_cases h : b ≤ n
  · exact ⟨b,hb,h,by omega⟩
  obtain ⟨u,hu⟩ := hn
  obtain ⟨v,hv⟩ := hb.odd_of_ne_two (by omega)
  exact ⟨a,ha,by omega,by omega⟩

lemma close (n p k : ℕ) (hs : k^2 ≤ n) (hk : 2 ≤ k) (h : n ≤ p+2*k)
    (strict : n = k^2 → n < p+2*k) : (n-p)^2 < 4*n := by
  by_cases he : n = k^2
  · have hl : n-p < 2*k := by
      have := strict he
      omega
    nlinarith [Nat.mul_self_lt_mul_self hl]
  have hl : n-p ≤ 2*k := by omega
  nlinarith [Nat.mul_self_le_mul_self hl, show k^2 < n by omega]

theorem main : H1 → H2 → OMA.R_oeis_a189025_R1.H2 := by
  intro leftGap rightGap n hn ho hc
  have hn4 : 4 ≤ n := by
    by_contra! h
    have : n = 2 ∨ n = 3 := by omega
    rcases this with rfl | rfl <;> exact hc (by decide)
  let k := Nat.sqrt n
  have hk : 2 ≤ k := Nat.le_sqrt.mpr hn4
  have hs : k^2 ≤ n := Nat.sqrt_le' n
  have h4 : 4 ≤ k^2 := by nlinarith
  have hu : n ≤ k^2+2*k := by
    have h : n < (k+1)^2 := Nat.lt_succ_sqrt' n
    nlinarith
  by_cases half : n < k^2+k
  · by_cases filled : ∃ p : ℕ, p.Prime ∧ k^2 ≤ p+k ∧ p ≤ k^2
    · obtain ⟨p,hp,hlo,hhi⟩ := filled
      exact ⟨p,hp,by omega,close n p k hs hk (by omega) (by intro; omega)⟩
    obtain ⟨p,hp,hpn,hnear⟩ := bridge n k (k^2) 1 ho (by omega) hs
      (by omega) hk (leftGap k hk filled)
    exact ⟨p,hp,hpn,close n p k hs hk (by omega) (by intro; omega)⟩
  · by_cases filled : ∃ p : ℕ, p.Prime ∧ k^2 ≤ p ∧ p ≤ k^2+k
    · obtain ⟨p,hp,hlo,hhi⟩ := filled
      exact ⟨p,hp,by omega,close n p k hs hk (by omega) (by intro; omega)⟩
    obtain ⟨p,hp,hpn,hnear⟩ := bridge n k (k^2+k) 2 ho (by omega) (by omega)
      (by omega) hk (rightGap k hk filled)
    exact ⟨p,hp,hpn,close n p k hs hk (by omega) (by intro; omega)⟩

end OMA.R_oeis_a189025_R1_H2_R1
