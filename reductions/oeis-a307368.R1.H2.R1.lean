import OMAReductions.R_oeis_a307368_R1

-- Reduction oeis-a307368.R1.H2.R1 of step oeis-a307368.R1.H2
-- Credit: @TehCoesy

namespace OMA.R_oeis_a307368_R1_H2_R1

-- A common scale for a lower sieve estimate and a semiprime upper estimate.
def H1 : Prop := ∀ a B : ℕ, 300 < a → ∃ X : ℕ, B ≤ X ∧
    a*X^3 < 3*Nat.totient (2*a)*((((Finset.Icc 2 (X^3)).filter fun m =>   X < m.minFac ∧ (2*a*m-1).Prime)).card * (Nat.log 2 X)^2)

def H2 : Prop := ∀ a : ℕ, 300 < a → ∃ B : ℕ, ∀ X ≥ B,
    3*Nat.totient (2*a)*(((((Finset.Icc (X+1) (X^2)).filter Nat.Prime).biUnion fun r =>   ((Finset.Icc r (X^3/r)).filter fun s => s.Prime ∧ (2*a*(r*s)-1).Prime).image (r * ·))).card * (Nat.log 2 X)^2) ≤ a*X^3

theorem main : H1 → H2 → OMA.R_oeis_a307368_R1.H2 := by
  intro h1 h2 a ha _
  obtain ⟨B,hB⟩ := h2 a ha
  obtain ⟨X,hXB,lower⟩ := h1 a (B+2) ha
  have hX : 2 ≤ X := by omega
  by_contra no
  have sub : ((Finset.Icc 2 (X^3)).filter fun m =>   X < m.minFac ∧ (2*a*m-1).Prime) ⊆ (((Finset.Icc (X+1) (X^2)).filter Nat.Prime).biUnion fun r =>   ((Finset.Icc r (X^3/r)).filter fun s => s.Prime ∧ (2*a*(r*s)-1).Prime).image (r * ·)) := by
    intro m hm
    obtain ⟨range,hmin,hq⟩ := Finset.mem_filter.mp hm
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp range
    have np : ¬ m.Prime := fun hp => no ⟨m,_,hp,hq,(Nat.sub_add_cancel (by nlinarith)).symm⟩
    let r := m.minFac
    let s := m/r
    have rp : r.Prime := Nat.minFac_prime (by omega)
    have rs : r ≤ s := Nat.minFac_le_div (by omega) np
    have eq : r*s = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
    have rx : X < r := hmin
    have small : s ≤ X^2 := by
      by_contra! h
      have := Nat.mul_lt_mul_of_pos_left h rp.pos
      nlinarith [Nat.mul_le_mul_right (X^2) rx.le]
    have sp : s.Prime := by
      by_contra hn
      have le : r ≤ s.minFac := Nat.minFac_le_of_dvd
        (Nat.minFac_prime (show s ≠ 1 by omega)).two_le
        ((Nat.minFac_dvd s).trans (by rw [← eq]; exact dvd_mul_left _ _))
      have sq := Nat.minFac_sq_le_self (show 0 < s by omega) hn
      nlinarith
    apply Finset.mem_biUnion.mpr
    refine ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨rx,rs.trans small⟩,rp⟩,?_⟩
    refine Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨rs,?_⟩,
      sp,by rw [eq]; exact hq⟩,eq⟩
    exact (Nat.le_div_iff_mul_le rp.pos).mpr (by rw [mul_comm,eq]; exact hi)
  exact lower.not_ge ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Finset.card_le_card sub))).trans (hB X (by omega)))

end OMA.R_oeis_a307368_R1_H2_R1
