import OMAReductions.R_oeis_a053728_R1

-- Reduction oeis-a053728.R1.H1.R1 of step oeis-a053728.R1.H1
-- Credit: @TehCoesy

namespace OMA.R_oeis_a053728_R1_H1_R1

-- Count each rejected complement only once, using its least factor.
-- Multiples of three allow both nonzero prime residues.
def H1 : Prop := ∀ n : ℕ, 256 < n → ¬ n.Prime → 3 ∣ n →
    ¬ (2*n-3).Prime → ¬ (2*n-5).Prime →
    let s := (Finset.Ico 7 n).filter Nat.Prime
    (s.filter fun p => (2*n-p).minFac ≤ (2*n-p) / (2*n-p).minFac).card < s.card

-- Otherwise discard the residue class producing a multiple of three.
def H2 : Prop := ∀ n : ℕ, 256 < n → ¬ n.Prime → ¬ 3 ∣ n →
    ¬ (2*n-3).Prime → ¬ (2*n-5).Prime →
    let s := (Finset.Ico 7 n).filter fun p => p.Prime ∧ ¬ 3 ∣ 2*n-p
    (s.filter fun p => (2*n-p).minFac ≤ (2*n-p) / (2*n-p).minFac).card < s.card

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma initial : ∀ i : Fin 257, 4 ≤ i.val →
    ∃ r : Fin 80, r.val ≤ i.val ∧ r.val.Prime ∧ (2*i.val-r.val).Prime := by
  decide +kernel

lemma survivor (n : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p < n)
    (hc : (s.filter fun p => (2*n-p).minFac ≤ (2*n-p) / (2*n-p).minFac).card < s.card) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p+r = 2*n := by
  by_contra h
  apply (not_le_of_gt hc)
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hprime, hlt⟩ := hs p hp
  refine Finset.mem_filter.mpr ⟨hp, Nat.minFac_le_div (by omega) ?_⟩
  exact fun hr => h ⟨p, 2*n-p, hprime, hr, by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a053728_R1.H1 := by
  intro h₁ h₂ m hm h8
  obtain ⟨n, rfl⟩ := hm
  rw [← two_mul]
  by_cases h : n ≤ 256
  · obtain ⟨r, hr, hp, hc⟩ := initial ⟨n, by omega⟩ (by change 4 ≤ n; omega)
    change r.val ≤ n at hr
    exact ⟨r.val, 2*n-r.val, hp, hc, by omega⟩
  by_cases hn : n.Prime
  · exact ⟨n, n, hn, hn, by omega⟩
  by_cases h3 : (2*n-3).Prime
  · exact ⟨3, 2*n-3, by decide, h3, by omega⟩
  by_cases h5 : (2*n-5).Prime
  · exact ⟨5, 2*n-5, by decide, h5, by omega⟩
  by_cases hd : 3 ∣ n
  · refine survivor n _ ?_ (h₁ n (by omega) hn hd h3 h5)
    intro p hp
    obtain ⟨hi, hpr⟩ := Finset.mem_filter.mp hp
    exact ⟨hpr, (Finset.mem_Ico.mp hi).2⟩
  · refine survivor n _ ?_ (h₂ n (by omega) hn hd h3 h5)
    intro p hp
    obtain ⟨hi, hpr⟩ := Finset.mem_filter.mp hp
    exact ⟨hpr.1, (Finset.mem_Ico.mp hi).2⟩

end OMA.R_oeis_a053728_R1_H1_R1
