import OMAReductions.R_oeis_a023192_R1

-- Reduction oeis-a023192.R1.H1.R1 of step oeis-a023192.R1.H1
-- Credit: @TehCoesy

namespace OMA.R_oeis_a023192_R1_H1_R1

-- A lower estimate along an unbounded sequence of scales. We stop
-- sieving p+2 at n/2, well below the square root throughout the block.
def H1 : Prop := ∀ N : ℕ, ∃ n : ℕ, N < n ∧
    n^2 / (4 * (Nat.log 2 n)^2) <
      ((Finset.Ioc (n^2) (2*n^2)).filter fun p : ℕ =>
        p.Prime ∧ n / 2 < (p+2).minFac).card

-- Upper estimate for balanced semiprime shifts.
def H2 : Prop := ∃ N : ℕ, ∀ n : ℕ, N < n →
    ((Finset.Ioc (n^2) (2*n^2)).filter fun p : ℕ =>
      p.Prime ∧ ∃ d ∈ Finset.Ioc (n/2) (2*n), Nat.Prime d ∧ d ∣ p+2 ∧
        ((p+2)/d).Prime ∧ d ≤ (p+2)/d).card ≤
      n^2 / (4 * (Nat.log 2 n)^2)

lemma cofactor {n m : ℕ} (hn : 32 < n) (hm : 1 < m) (hb : m ≤ 2*n^2+2)
    (hr : n/2 < m.minFac) (hc : ¬ m.Prime) : (m / m.minFac).Prime := by
  let d := m.minFac
  let e := m / d
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have he : d ≤ e := Nat.minFac_le_div (by omega) hc
  have hde : d*e = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have h2 := hd.two_le
  change n/2 < d at hr
  change e.Prime
  by_contra h
  have hf : e.minFac.Prime := Nat.minFac_prime (by omega)
  have hdiv : e ∣ m := ⟨d, by rw [mul_comm]; exact hde.symm⟩
  have hle : d ≤ e.minFac :=
    Nat.minFac_le_of_dvd hf.two_le (dvd_trans (Nat.minFac_dvd e) hdiv)
  have hs : d*d ≤ e := by
    simpa only [sq] using (le_trans (Nat.pow_le_pow_left hle 2)
      (Nat.minFac_sq_le_self (by omega : 0 < e) h))
  have hlarge : 4 < d := by omega
  have hsq := Nat.mul_self_le_mul_self (show n ≤ 2*d by omega)
  have hcube := Nat.mul_le_mul_left d hs
  have hbound := Nat.mul_le_mul_right (d*d) (show 17 ≤ d by omega)
  nlinarith

theorem main : H1 → H2 → OMA.R_oeis_a023192_R1.H1 := by
  intro lower upper
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨N, hu⟩ := upper
  obtain ⟨n, hn, hl⟩ := lower (max (max N 32) B)
  have hnB : B < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hnN : N < n := by omega
  have hn32 : 32 < n := by omega
  by_contra h
  apply (not_le_of_gt hl)
  refine le_trans (Finset.card_le_card ?_) (hu n hnN)
  intro p hp
  obtain ⟨hi, hprime, hrough⟩ := Finset.mem_filter.mp hp
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hi
  have hc : ¬ (p+2).Prime := fun ht => h ⟨p, ⟨hprime, ht⟩, by nlinarith⟩
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p+2) hc
  have hd : (p+2).minFac ≤ 2*n := by
    by_contra! hbig
    nlinarith [Nat.mul_self_le_mul_self hbig.le]
  exact Finset.mem_filter.mpr ⟨hi, hprime, (p+2).minFac,
    Finset.mem_Ioc.mpr ⟨hrough, hd⟩, Nat.minFac_prime (by omega), Nat.minFac_dvd _,
    cofactor hn32 (by omega) (by omega) hrough hc, Nat.minFac_le_div (by omega) hc⟩

end OMA.R_oeis_a023192_R1_H1_R1
