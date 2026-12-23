import OMAReductions.R_oeis_a368690_R1

-- Credit: @TehCoesy
namespace OMA.R_oeis_a368690_R1_H2_R2
open OMA.S_oeis_a368690

-- Only a subsequence needs to be bounded.
def H1 : Prop := ∀ n : ℕ, 100 < n →
    ∃ B : ℕ, ∀ i : ℕ, ∃ j : ℕ, i ≤ j ∧ g^[j] n ≤ B

-- Check cycles only at a minimum and only within one period.
-- Reachability matters: 1 is a fixed point outside the intended domain.
def H2 : Prop := ∀ n i p : ℕ, 100 < n → 0 < p →
    let x := g^[i] n
    g^[p] x = x → (∀ k : ℕ, k < p → x ≤ g^[k] x) → x = 2

lemma floorTail (n : ℕ) (h : ∃ B : ℕ, ∀ i : ℕ, ∃ j : ℕ, i ≤ j ∧ g^[j] n ≤ B) :
    ∃ B t : ℕ, (∀ j : ℕ, t ≤ j → B ≤ g^[j] n) ∧
      ∀ i : ℕ, ∃ j : ℕ, i ≤ j ∧ g^[j] n ≤ B := by
  classical
  let B := Nat.find h
  refine ⟨B, ?_⟩
  by_cases hz : B = 0
  · exact ⟨0,fun _ _ => hz ▸ Nat.zero_le _,Nat.find_spec h⟩
  have less : ¬ ∀ i : ℕ, ∃ j : ℕ, i ≤ j ∧ g^[j] n ≤ B-1 :=
    Nat.find_min h (show B-1 < B by omega)
  push Not at less
  obtain ⟨t,ht⟩ := less
  exact ⟨t,fun j hj => by have := ht j hj; omega,Nat.find_spec h⟩

theorem main : H1 → H2 → OMA.R_oeis_a368690_R1.H2 := by
  intro h1 h2 n hn _
  obtain ⟨B,t,low,visit⟩ := floorTail n (h1 n hn)
  obtain ⟨i,hi,li⟩ := visit t
  obtain ⟨j,hj,lj⟩ := visit (i+1)
  refine ⟨i,h2 n i (j-i) hn (by omega) ?_ ?_⟩
  · rw [← Function.iterate_add_apply,Nat.sub_add_cancel (by omega : i ≤ j)]
    exact le_antisymm (lj.trans (low i hi)) (li.trans (low j (by omega)))
  · intro k _
    rw [← Function.iterate_add_apply]
    exact li.trans (low _ (by omega))

end OMA.R_oeis_a368690_R1_H2_R2
