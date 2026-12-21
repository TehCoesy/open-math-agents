import OMAReductions.R_oeis_a257340_R1
import Mathlib.Data.Nat.Prime.Defs

-- Reduction oeis-a257340.R1.H2.R1 of step oeis-a257340.R1.H2
-- Credit: @TehCoesy

namespace OMA.R_oeis_a257340_R1_H2_R1

open OMA.S_oeis_a257340

-- Only mixed-prime obstructions remain. A bad tail must avoid every
-- multiple of v, even ones much larger than the greedy minimum.
def H1 : Prop := ∀ a : ℕ → ℕ, a 0 = 1 →
    (∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ v : ℕ, 0 < v → 2 ∣ v → (∀ p : ℕ, p.Prime → ∀ k : ℕ, v ≠ p^k) →
    ∀ N : ℕ, (∀ j < N, a j ≠ v) → (∀ j ≥ N, ¬ v ∣ a j) →
    ∃ n ≥ N, ∀ j < n, Adjacent (position j) (position n) → Nat.Coprime v (a j)

def H2 : Prop := ∀ a : ℕ → ℕ, a 0 = 1 →
    (∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ v : ℕ, 0 < v → ¬ 2 ∣ v → (∀ p : ℕ, p.Prime → ∀ k : ℕ, v ≠ p^k) →
    ∀ N : ℕ, (∀ j < N, a j ≠ v) → (∀ j ≥ N, ¬ v ∣ a j) →
    ∃ n ≥ N, ∀ j < n, Adjacent (position j) (position n) → Nat.Coprime v (a j)

lemma step_ne (x y : ℤ) : nextPosition x y ≠ (0,0) := by
  unfold nextPosition
  split_ifs <;> simp only [ne_eq, Prod.mk.injEq] <;> omega

lemma step_inj (x y u v : ℤ) (h : nextPosition x y = nextPosition u v) :
    (x,y) = (u,v) := by
  unfold nextPosition at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h ⊢ <;> omega

lemma distinct {i j : ℕ} (h : position i = position j) : i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => exact (step_ne (position j).1 (position j).2 h.symm).elim
  | succ i ih =>
    cases j with
    | zero => exact (step_ne (position i).1 (position i).2 h).elim
    | succ j =>
      exact congrArg Nat.succ (ih (step_inj (position i).1 (position i).2
        (position j).1 (position j).2 h))

lemma avoid (z : ℤ × ℤ) : ∃ B : ℕ, ∀ n ≥ B, position n ≠ z := by
  by_cases h : ∃ i, position i = z
  · obtain ⟨i,rfl⟩ := h
    exact ⟨i+1, fun n hn he => by have := distinct he; omega⟩
  exact ⟨0,fun n _ he => h ⟨n,he⟩⟩

lemma escape (N : ℕ) :
    ∃ B : ℕ, ∀ n ≥ B, ∀ j < N, ¬ Adjacent (position j) (position n) := by
  induction N with
  | zero => exact ⟨0,fun _ _ _ h => by omega⟩
  | succ i ih =>
    obtain ⟨B,hB⟩ := ih
    obtain ⟨l,hl⟩ := avoid ((position i).1-1,(position i).2)
    obtain ⟨r,hr⟩ := avoid ((position i).1+1,(position i).2)
    obtain ⟨u,hu⟩ := avoid ((position i).1,(position i).2+1)
    obtain ⟨d,hd⟩ := avoid ((position i).1,(position i).2-1)
    refine ⟨B+l+r+u+d, ?_⟩
    intro n hn j hj ha
    by_cases h : j < i
    · exact hB n (by omega) j h ha
    have he : j = i := by omega
    subst j
    specialize hl n (by omega)
    specialize hr n (by omega)
    specialize hu n (by omega)
    specialize hd n (by omega)
    unfold Adjacent at ha
    cases ei : position i with
    | mk x y =>
      cases en : position n with
      | mk a b =>
        simp only [ei,en,ne_eq,Prod.mk.injEq] at hl hr hu hd ha
        omega

lemma clear_multiple {a : ℕ → ℕ}
    (hg : ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n))
    {n v : ℕ} (h : v ∣ a n) :
    ∀ j < n, Adjacent (position j) (position n) → Nat.Coprime v (a j) := by
  intro j hj ha
  exact Nat.Coprime.of_dvd_left h ((hg n (by omega)).1.2.2 j hj ha)

lemma clear_power {a : ℕ → ℕ}
    (hg : ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n))
    {p : ℕ} (hp : p.Prime) (k N : ℕ) :
    ∃ n ≥ N, ∀ j < n, Adjacent (position j) (position n) → Nat.Coprime (p^k) (a j) := by
  by_cases h : ∃ n ≥ N, p ∣ a n
  · obtain ⟨n,hn,hd⟩ := h
    exact ⟨n,hn,fun j hj ha => (clear_multiple hg hd j hj ha).pow_left k⟩
  obtain ⟨B,hB⟩ := escape N
  refine ⟨B+N,by omega,?_⟩
  intro j hj ha
  have hjN : N ≤ j := by
    by_contra! hlt
    exact hB (B+N) (by omega) j hlt ha
  exact (hp.coprime_iff_not_dvd.mpr fun hd => h ⟨j,hjN,hd⟩).pow_left k

theorem main : H1 → H2 → OMA.R_oeis_a257340_R1.H2 := by
  intro h₁ h₂ a h0 hg v hv N hN
  by_cases h : ∃ p : ℕ, p.Prime ∧ ∃ k : ℕ, v = p^k
  · obtain ⟨p,hp,k,rfl⟩ := h
    exact clear_power hg hp k N
  push_neg at h
  by_cases hd : ∃ n ≥ N, v ∣ a n
  · obtain ⟨n,hn,hm⟩ := hd
    exact ⟨n,hn,clear_multiple hg hm⟩
  push_neg at hd
  by_cases he : 2 ∣ v
  · exact h₁ a h0 hg v hv he h N hN hd
  · exact h₂ a h0 hg v hv he h N hN hd

end OMA.R_oeis_a257340_R1_H2_R1
