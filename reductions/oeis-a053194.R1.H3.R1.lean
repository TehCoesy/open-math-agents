import OMAReductions.R_oeis_a053194_R1

-- Reduction oeis-a053194.R1.H3.R1 of step oeis-a053194.R1.H3
-- Credit: @TehCoesy

namespace OMA.R_oeis_a053194_R1_H3_R1

open OMA.S_oeis_a053194

-- A squarefree product a*p*r has cototient
-- (p+a-1)*(r+a-1) - a*(a-1). For a = 3 the shifted target is 2*n+5.
-- When this is prime one needs a different shift.
def H1 : Prop := Goldbach → ∀ n : ℕ, 256 < n → n.Prime → n % 3 = 1 →
    (2*n-1).Prime → (2*n+5).Prime →
    (∀ p q : ℕ, p.Prime → q.Prime → p+q = 2*n → p = q) →
    ∃ a p r : ℕ, 5 ≤ a ∧ a.Prime ∧ p.Prime ∧ r.Prime ∧
      a ≠ p ∧ r ≠ a ∧ r ≠ p ∧
      (p+(a-1))*(r+(a-1)) = (2*n-1)+a*(a-1)

-- For a composite shift, first try the factorization with a = 3.
-- This hypothesis is needed only if no such factorization works.
def H2 : Prop := Goldbach → ∀ n : ℕ, 256 < n → n.Prime → n % 3 = 1 →
    (2*n-1).Prime → ¬ (2*n+5).Prime →
    (¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 3 ≠ p ∧ r ≠ 3 ∧ r ≠ p ∧
      (p+2)*(r+2) = 2*n+5) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = 2*n ∧ p ≠ q

lemma shifted {a p r m : ℕ} (ha : a.Prime) (hp : p.Prime) (hr : r.Prime)
    (hap : a ≠ p) (hra : r ≠ a) (hrp : r ≠ p)
    (h : (p+(a-1))*(r+(a-1)) = m+a*(a-1)) :
    ∃ d r : ℕ, 1 < d ∧ r.Prime ∧ ¬ r ∣ d ∧ r*(d-d.totient)+d.totient = m := by
  have ha2 := ha.two_le
  have hp2 := hp.two_le
  refine ⟨a*p, r, by nlinarith, hr, ?_, ?_⟩
  · intro hd
    rcases hr.dvd_mul.mp hd with h1 | h2
    · exact hra ((Nat.prime_dvd_prime_iff_eq hr ha).mp h1)
    · exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp h2)
  · have ht := Nat.totient_le (a*p)
    rw [Nat.totient_mul ((Nat.coprime_primes ha hp).mpr hap),
      Nat.totient_prime ha, Nat.totient_prime hp] at ht ⊢
    have hsub := Nat.sub_add_cancel ht
    have ea : a = (a-1)+1 := by omega
    have ep : p = (p-1)+1 := by omega
    have ec : a*p - (a-1)*(p-1) = p+(a-1) := by
      have e : a*p = ((a-1)+1)*((p-1)+1) := congrArg₂ Nat.mul ea ep
      nlinarith
    rw [ec]
    nlinarith [congrArg (fun x => x*(a-1)) ea, congrArg (fun x => (a-1)*x) ep]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma initial : ∀ i : Fin 257, i.val.Prime → 3 < i.val →
    ∃ p : Fin 32, p.val < i.val ∧ p.val.Prime ∧ (2*i.val-p.val).Prime := by
  decide +kernel

theorem main : H1 → H2 → OMA.R_oeis_a053194_R1.H3 := by
  intro h₁ h₂ gold n hn h3 he ht
  have hb : 256 < n := by
    by_contra! h
    obtain ⟨p,hp,hpr,hq⟩ := initial ⟨n, by omega⟩ hn h3
    change p.val < n at hp
    have := he p.val (2*n-p.val) hpr hq (by omega)
    omega
  have hmod : n % 3 = 1 := by
    have h0 := (Nat.prime_def_lt'.mp hn).2 3 (by decide) h3
    have h2 := (Nat.prime_def_lt'.mp ht).2 3 (by decide) (by omega)
    omega
  by_cases hs : (2*n+5).Prime
  · obtain ⟨a,p,r,_,ha,hp,hr,hap,hra,hrp,h⟩ := h₁ gold n hb hn hmod ht hs he
    exact shifted ha hp hr hap hra hrp h
  by_cases h : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 3 ≠ p ∧ r ≠ 3 ∧ r ≠ p ∧
      (p+2)*(r+2) = 2*n+5
  · obtain ⟨p,r,hp,hr,hp3,hr3,hrp,hpr⟩ := h
    apply shifted (a := 3) (by decide) hp hr hp3 hr3 hrp
    change (p+2)*(r+2) = (2*n-1)+6
    omega
  obtain ⟨p,q,hp,hq,hpq,hne⟩ := h₂ gold n hb hn hmod ht hs h
  exact (hne (he p q hp hq hpq)).elim

end OMA.R_oeis_a053194_R1_H3_R1
