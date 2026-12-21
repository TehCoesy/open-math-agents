import OMAReductions.R_oeis_a053728_R1

-- Reduction oeis-a053728.R1.H2.R1 of step oeis-a053728.R1.H2
-- Credit: @TehCoesy

namespace OMA.R_oeis_a053728_R1_H2_R1

-- Once 3 is excluded, both endpoints must have the same residue as
-- the center modulo 6. Sieve the two endpoints up to their own square
-- roots so even a small left endpoint is never sieved out by itself.
def H1 : Prop := ∀ q : ℕ, q.Prime → 256 < q → q % 3 = 1 →
    ¬ (2*q-3).Prime → ¬ ((q-6).Prime ∧ (q+6).Prime) →
    ∃ k : ℕ, 2 ≤ k ∧ 6*k+5 ≤ q ∧
      ∀ d : ℕ, 2 ≤ d →
        (d ≤ Nat.sqrt (q-6*k) → ¬ d ∣ q-6*k) ∧
        (d ≤ Nat.sqrt (q+6*k) → ¬ d ∣ q+6*k)

def H2 : Prop := ∀ q : ℕ, q.Prime → 256 < q → q % 3 = 2 →
    ¬ (2*q-3).Prime → ¬ ((q-6).Prime ∧ (q+6).Prime) →
    ∃ k : ℕ, 2 ≤ k ∧ 6*k+5 ≤ q ∧
      ∀ d : ℕ, 2 ≤ d →
        (d ≤ Nat.sqrt (q-6*k) → ¬ d ∣ q-6*k) ∧
        (d ≤ Nat.sqrt (q+6*k) → ¬ d ∣ q+6*k)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma small : ∀ i : Fin 257, i.val.Prime → 5 ≤ i.val →
    ∃ r : Fin 128, r.val < i.val ∧ r.val.Prime ∧ (2*i.val-r.val).Prime := by
  decide +kernel

theorem main : H1 → H2 → OMA.R_oeis_a053728_R1.H2 := by
  intro h₁ h₂ q hq h5
  by_cases hs : q ≤ 256
  · obtain ⟨r, hr, hp, hc⟩ := small ⟨q, by omega⟩ hq h5
    change r.val < q at hr
    exact ⟨r.val, 2*q-r.val, hp, hc, by omega, by omega⟩
  by_cases h3 : (2*q-3).Prime
  · exact ⟨3, 2*q-3, by decide, h3, by omega, by omega⟩
  by_cases h6 : (q-6).Prime ∧ (q+6).Prime
  · exact ⟨q-6, q+6, h6.1, h6.2, by omega, by omega⟩
  have hn : q % 3 ≠ 0 := fun h =>
    (Nat.prime_def_lt'.mp hq).2 3 (by decide) (by omega) (Nat.dvd_of_mod_eq_zero h)
  have hu := (show q % 3 = 1 ∨ q % 3 = 2 by omega).elim
    (fun h => h₁ q hq (by omega) h h3 h6)
    (fun h => h₂ q hq (by omega) h h3 h6)
  obtain ⟨k, hk, hb, hd⟩ := hu
  refine ⟨q-6*k, q+6*k, ?_, ?_, by omega, by omega⟩
  · exact Nat.prime_def_le_sqrt.mpr ⟨by omega, fun d h => (hd d h).1⟩
  · exact Nat.prime_def_le_sqrt.mpr ⟨by omega, fun d h => (hd d h).2⟩

end OMA.R_oeis_a053728_R1_H2_R1
