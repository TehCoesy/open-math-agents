import OMAReductions.R_oeis_a164338_R1
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.BigOperators.Group.List.Basic

-- Reduction oeis-a164338.R1.H2.R1 of step oeis-a164338.R1.H2
-- Credit: @TehCoesy

namespace OMA.R_oeis_a164338_R1_H2_R1

open OMA.S_oeis_a164338

-- Each residue cycle needs just one representative. A bound is only
-- required on the subsequence returning to that residue.
def H1 : Prop := ∀ n : ℕ, n % 9 = 0 →
  ∃ B : ℕ, ∀ k : ℕ, (rats^[k]) n ≤ B

def H2 : Prop := ∀ n : ℕ, n % 9 = 1 →
  (∃ B : ℕ, ∀ k : ℕ, (rats^[6*k]) n ≤ B) ∨
  (∃ k j : ℕ, (rats^[6*k]) n = (rats^[6*j+2]) 12334444)

def H3 : Prop := ∀ n : ℕ, n % 9 = 3 →
  ∃ B : ℕ, ∀ k : ℕ, (rats^[2*k]) n ≤ B

lemma checksum (l : List ℕ) : Nat.ofDigits 10 l % 9 = l.sum % 9 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [Nat.ofDigits_cons, List.sum_cons]; omega

lemma perm (n : ℕ) (l : List ℕ) (h : l.Perm (Nat.digits 10 n)) :
    Nat.ofDigits 10 l % 9 = n % 9 := by
  rw [checksum, h.sum_eq, ← checksum, Nat.ofDigits_digits]

lemma residue (n : ℕ) : rats n % 9 = (2*n) % 9 := by
  unfold rats
  dsimp only
  rw [perm _ _ (List.mergeSort_perm _ _)]
  have := perm n _ (List.reverse_perm (l := Nat.digits 10 n))
  omega

lemma twice (n : ℕ) : rats n % 9 = (2 * (n % 9)) % 9 := by
  rw [residue, Nat.mul_mod 2 n 9]

lemma six (n : ℕ) : (rats^[6]) n % 9 = n % 9 := by
  change rats (rats (rats (rats (rats (rats n))))) % 9 = n % 9
  simp only [twice]
  have tab : ∀ i : Fin 9,
      (2*((2*((2*((2*((2*((2*i.val)%9))%9))%9))%9))%9))%9 = i.val := by decide
  exact tab ⟨n%9, Nat.mod_lt _ (by decide)⟩

lemma creeper_phase (j : ℕ) : (rats^[6*j+2]) 12334444 % 9 = 1 := by
  induction j with
  | zero =>
    change rats (rats 12334444) % 9 = 1
    rw [twice, twice, show 12334444 % 9 = 7 by decide]
  | succ j ih =>
    rw [show 6*(j+1)+2 = 6+(6*j+2) by omega, Function.iterate_add_apply, six, ih]

lemma normalize (n : ℕ) : ∃ t : ℕ, t ≤ 5 ∧
    ((rats^[t]) n % 9 = 0 ∨ (rats^[t]) n % 9 = 1 ∨ (rats^[t]) n % 9 = 3) := by
  have step (i : ℕ) : (rats^[i+1]) n % 9 = (2*((rats^[i]) n)) % 9 := by
    rw [Function.iterate_succ_apply', residue]
  have a := step 0
  have b := step 1
  have c := step 2
  have d := step 3
  have e := step 4
  simp only [Nat.reduceAdd] at a b c d e
  have options : (rats^[0]) n % 9 < 9 := Nat.mod_lt _ (by decide)
  by_cases h : (rats^[0]) n % 9 = 0 ∨ (rats^[0]) n % 9 = 1 ∨ (rats^[0]) n % 9 = 3
  · exact ⟨0,by decide,h⟩
  by_cases u : (rats^[1]) n % 9 = 1 ∨ (rats^[1]) n % 9 = 3
  · exact ⟨1,by decide,Or.inr u⟩
  by_cases v : (rats^[2]) n % 9 = 1
  · exact ⟨2,by decide,Or.inr (Or.inl v)⟩
  by_cases w : (rats^[3]) n % 9 = 1
  · exact ⟨3,by decide,Or.inr (Or.inl w)⟩
  by_cases z : (rats^[4]) n % 9 = 1
  · exact ⟨4,by decide,Or.inr (Or.inl z)⟩
  refine ⟨5,by decide,Or.inr (Or.inl ?_)⟩
  have cases9 : (rats^[0]) n % 9 = 2 ∨ (rats^[0]) n % 9 = 4 ∨
      (rats^[0]) n % 9 = 5 ∨ (rats^[0]) n % 9 = 6 ∨
      (rats^[0]) n % 9 = 7 ∨ (rats^[0]) n % 9 = 8 := by omega
  rcases cases9 with h' | h' | h' | h' | h' | h' <;> omega

lemma cycle (n t s : ℕ) (hs : 0 < s)
    (hb : ∃ B : ℕ, ∀ k : ℕ, (rats^[s*k]) ((rats^[t]) n) ≤ B) :
    ∃ k p : ℕ, 0 < p ∧ (rats^[k+p]) n = (rats^[k]) n := by
  obtain ⟨B,hB⟩ := hb
  let f : ℕ → Fin (B+1) := fun k => ⟨_,Nat.lt_succ_of_le (hB k)⟩
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have aux (a b : ℕ) (hlt : a < b) (h : f a = f b) :
      ∃ k p : ℕ, 0 < p ∧ (rats^[k+p]) n = (rats^[k]) n := by
    have ht := Nat.mul_lt_mul_of_pos_left hlt hs
    refine ⟨s*a+t,s*b-s*a,by omega,?_⟩
    rw [show s*a+t+(s*b-s*a) = s*b+t by omega, Function.iterate_add_apply,
      Function.iterate_add_apply]
    exact congrArg Fin.val h.symm
  rcases lt_or_gt_of_ne hne with h | h
  · exact aux i j h he
  · exact aux j i h he.symm

theorem main : H1 → H2 → H3 → OMA.R_oeis_a164338_R1.H2 := by
  intro h₀ h₁ h₃ n _
  obtain ⟨t,_,h | h | h⟩ := normalize n
  · left
    apply cycle n t 1 (by decide)
    simpa only [one_mul] using h₀ _ h
  · rcases h₁ _ h with hb | ⟨k,j,hj⟩
    · exact Or.inl (cycle n t 6 (by decide) hb)
    · exact Or.inr ⟨6*k+t,6*j+2,by rw [Function.iterate_add_apply]; exact hj⟩
  · exact Or.inl (cycle n t 2 (by decide) (h₃ _ h))

end OMA.R_oeis_a164338_R1_H2_R1
