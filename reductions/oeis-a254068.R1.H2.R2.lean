import OMAReductions.R_oeis_a254068_R1

-- Credit: @TehCoesy
namespace OMA.R_oeis_a254068_R1_H2_R2
open OMA.S_oeis_a254068

def H1 : Prop := ∀ n : ℕ, 1 < n → n % 4 = 0 →
    ∃ k m : ℕ, 0 < m ∧ m < n ∧ F^[k] (F (4*n-3)) = 4*m-3

def H2 : Prop := ∀ n : ℕ, n % 4 = 3 →
    ∃ k m : ℕ, 0 < m ∧ m < n ∧ F^[k] (3*n-2) = 4*m-3

lemma stripFour (x : ℕ) (hx : 0 < x) :
    4*x / 2^padicValNat 2 (4*x) = x / 2^padicValNat 2 x := by
  have val : padicValNat 2 4 = 2 := by
    rw [show 4 = 2^2 by rfl,padicValNat.pow,padicValNat.self (by decide)]
  rw [padicValNat.mul (by decide) hx.ne',val,pow_add]
  exact Nat.mul_div_mul_left _ _ (by decide : 0 < 4)

lemma oddRow (n : ℕ) (h : n % 2 = 1) : F (4*n-3) = 3*n-2 := by
  unfold F
  rw [show 3*(4*n-3)+1 = 4*(3*n-2) by omega,stripFour _ (by omega),
    padicValNat.eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 3*n-2),pow_zero,Nat.div_one]

lemma sameRow (m : ℕ) (hm : 0 < m) : F (4*(4*m-2)-3) = F (4*m-3) := by
  unfold F
  rw [show 3*(4*(4*m-2)-3)+1 = 4*(3*(4*m-3)+1) by omega,stripFour _ (by omega)]

lemma rows (a : H1) (b : H2) (n : ℕ) (hn : 0 < n) :
    ∃ k : ℕ, F^[k] (F (4*n-3)) = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n = 1
    · subst n
      exact ⟨0,oddRow 1 (by decide)⟩
    by_cases two : n % 4 = 2
    · let m := (n+2)/4
      have hm : 0 < m := by dsimp [m]; omega
      have eq : n = 4*m-2 := by dsimp [m]; omega
      rw [eq,sameRow m hm]
      exact ih m (by omega) hm
    have down : ∃ k m : ℕ, 0 < m ∧ m < n ∧ F^[k] (F (4*n-3)) = 4*m-3 := by
      by_cases zero : n % 4 = 0
      · exact a n (by omega) zero
      rw [oddRow n (by omega)]
      by_cases three : n % 4 = 3
      · exact b n three
      exact ⟨0,(3*n+1)/4,by omega,by omega,by change 3*n-2 = _; omega⟩
    obtain ⟨k,m,hm,lt,eq⟩ := down
    obtain ⟨j,hj⟩ := ih m lt hm
    exact ⟨j+1+k,by rw [Function.iterate_add_apply,eq,Function.iterate_succ_apply,hj]⟩

theorem main : H1 → H2 → OMA.R_oeis_a254068_R1.H2 := by
  intro a b n hn
  obtain ⟨k,hk⟩ := rows a b n (by omega)
  exact ⟨k+1,hk⟩

end OMA.R_oeis_a254068_R1_H2_R2
