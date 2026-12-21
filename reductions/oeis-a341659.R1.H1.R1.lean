import OMAReductions.R_oeis_a341659_R1
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith

-- Reduction oeis-a341659.R1.H1.R1 of step oeis-a341659.R1.H1
-- Credit: @TehCoesy

namespace OMA.R_oeis_a341659_R1_H1_R1

-- On arbitrarily large blocks, count prime pairs for which the
-- quadratic has survived trial division only through q.
def H1 : Prop := ∀ B : ℕ, ∃ n : ℕ, B < n ∧
    n / (Nat.log 2 n)^3 <
      ((Finset.Ioc n (2*n)).filter fun q =>
        let p := 2*q+1
        q.Prime ∧ p.Prime ∧ q < (p^2+p+1).minFac).card

-- Bound the exceptions by counting only the two-prime products
-- straddling p, with the smaller factor in the indicated window.
def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, B < n →
    ((Finset.Ioc n (2*n)).filter fun q =>
      let p := 2*q+1
      let r := p^2+p+1
      q.Prime ∧ p.Prime ∧ ∃ d ∈ Finset.Ioc q p,
        d.Prime ∧ d ∣ r ∧ (r/d).Prime ∧ p < r/d ∧ r/d ≤ 2*p).card ≤
      n / (Nat.log 2 n)^3

lemma exceptions (q : ℕ) (hq : 5 ≤ q) (p r : ℕ)
    (hp : p = 2*q+1) (hr : r = p^2+p+1)
    (hrough : q < r.minFac) (hc : ¬ r.Prime) :
    ∃ d ∈ Finset.Ioc q p, d.Prime ∧ d ∣ r ∧
      (r/d).Prime ∧ p < r/d ∧ r/d ≤ 2*p := by
  let d := r.minFac
  let e := r/d
  have hr1 : 1 < r := by omega
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hde : d*e = r := Nat.mul_div_cancel' (Nat.minFac_dvd r)
  change q < d at hrough
  have hs : d^2 ≤ r := Nat.minFac_sq_le_self (by omega) hc
  have hdp : d ≤ p := by
    by_contra! h
    nlinarith [Nat.mul_self_le_mul_self (show p+1 ≤ d by omega)]
  have hpe : p < e := by
    by_contra! h
    nlinarith [Nat.mul_le_mul hdp h]
  have he : e ≤ 2*p := by
    by_contra! h
    have hmul := Nat.mul_le_mul (show q+1 ≤ d by omega) (show 2*p+1 ≤ e by omega)
    rw [hp] at hmul hr
    nlinarith
  refine ⟨d,Finset.mem_Ioc.mpr ⟨hrough,hdp⟩,hd,Nat.minFac_dvd r,?_,hpe,he⟩
  change e.Prime
  by_contra hcomp
  have hediv : e ∣ r := ⟨d, by rw [mul_comm]; exact hde.symm⟩
  have hm : d ≤ e.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (by omega : e ≠ 1)).two_le
    (dvd_trans (Nat.minFac_dvd e) hediv)
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < e) hcomp
  have hmin : q+1 ≤ e.minFac := by omega
  nlinarith [Nat.mul_self_le_mul_self hmin]

theorem main : H1 → H2 → OMA.R_oeis_a341659_R1.H1 := by
  intro lower upper
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨N,hu⟩ := upper
  obtain ⟨n,hn,hl⟩ := lower (B+N+5)
  by_contra h
  apply not_le_of_gt hl
  refine le_trans (Finset.card_le_card ?_) (hu n (by omega))
  intro q hq
  obtain ⟨hi,hprime,hp,hrough⟩ := Finset.mem_filter.mp hq
  have hnq := (Finset.mem_Ioc.mp hi).1
  refine Finset.mem_filter.mpr ⟨hi,hprime,hp,?_⟩
  apply exceptions q (by omega) _ _ rfl rfl hrough
  exact fun hr => h ⟨q,⟨by omega,hprime,hp,hr⟩,by omega⟩

end OMA.R_oeis_a341659_R1_H1_R1
