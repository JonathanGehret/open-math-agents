import OMAReductions.R_oeis_a237588_R1

-- Reduction oeis-a237588.R1.H2.R1 of step oeis-a237588.R1.H2
-- Credit: @JonathanGehret

/-!
# Odd-square and prime-power elimination for even almost perfect numbers

Suppose `n >= 1` is even, not a power of `2`, and satisfies `sigma(n) = 2n - 1`.
Writing `n = 2^k * m` with `k >= 1` and `m > 1` odd, multiplicativity of `sigma` gives
`(2^(k+1) - 1) * sigma(m) = 2^(k+1) * m - 1`, which forces `sigma(m)` to be odd, hence every
prime exponent in `m` is even, so `m = b^2` for an odd integer `b > 1`. Rewriting the identity
yields `(2^(k+1) - 1) * (sigma(b^2) - b^2) = b^2 - 1`.

If `b = p^r` is an odd prime power, then `(p - 1) * (sigma(p^(2r)) - p^(2r)) = p^(2r) - 1`,
forcing `2^(k+1) - 1 = p - 1` and `p = 2^(k+1)`, contradicting `Odd p`. Therefore `b` has at
least two distinct odd prime factors, reducing `oeis-a237588.R1.H2` cleanly to:
- `H1`: no odd `b` with `b.primeFactors.card = 2` satisfies the equation;
- `H2`: no odd `b` with `3 <= b.primeFactors.card` satisfies the equation.
-/

namespace OMA.R_oeis_a237588_R1_H2_R1

open ArithmeticFunction OMA.S_oeis_a237588

/-- No odd `b` with exactly two distinct prime factors satisfies `(2^(k+1) - 1) * (sigma(b^2) - b^2) = b^2 - 1`. -/
def H1 : Prop :=
  ∀ k b : ℕ, 1 ≤ k → Odd b → b.primeFactors.card = 2 →
    (2 ^ (k + 1) - 1) * (sigma 1 (b ^ 2) - b ^ 2) ≠ b ^ 2 - 1

/-- No odd `b` with at least three distinct prime factors satisfies `(2^(k+1) - 1) * (sigma(b^2) - b^2) = b^2 - 1`. -/
def H2 : Prop :=
  ∀ k b : ℕ, 1 ≤ k → Odd b → 3 ≤ b.primeFactors.card →
    (2 ^ (k + 1) - 1) * (sigma 1 (b ^ 2) - b ^ 2) ≠ b ^ 2 - 1

lemma odd_sigma_prime_pow_iff {p e : ℕ} (hp : p.Prime) (hodd : Odd p) :
    Odd (sigma 1 (p ^ e)) ↔ Even e := by
  rw [sigma_one_apply_prime_pow hp]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.odd_add, Nat.even_add_one]
    have hpow : Odd (p ^ (e + 1)) := hodd.pow
    constructor
    · intro h he
      exact (Nat.not_even_iff_odd.mpr hpow) (h.mp (ih.mpr he))
    · intro h
      have hne : ¬ Odd (∑ i ∈ Finset.range (e + 1), p ^ i) := fun ho => h (ih.mp ho)
      exact ⟨fun ho => absurd ho hne, fun he => absurd he (Nat.not_even_iff_odd.mpr hpow)⟩

lemma even_factorization_of_odd_sigma {m : ℕ} (hm : m ≠ 0) (hodd : Odd m)
    (hsig : Odd (sigma 1 m)) :
    ∀ p ∈ m.primeFactors, Even (m.factorization p) := by
  have hprod : sigma 1 m = ∏ p ∈ m.primeFactors, sigma 1 (p ^ m.factorization p) := by
    have h := isMultiplicative_sigma.multiplicative_factorization (sigma 1) hm
    simpa [Finsupp.prod, Nat.support_factorization] using h
  rw [hprod] at hsig
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_odd : Odd p := by
    have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    exact hodd.of_dvd_nat hdvd
  have hnot2 : ¬ 2 ∣ sigma 1 (p ^ m.factorization p) := by
    intro h2
    have h2prod : 2 ∣ ∏ q ∈ m.primeFactors, sigma 1 (q ^ m.factorization q) :=
      dvd_trans h2 (Finset.dvd_prod_of_mem _ hp)
    exact (Nat.not_even_iff_odd.mpr hsig) (even_iff_two_dvd.mpr h2prod)
  exact (odd_sigma_prime_pow_iff hp_prime hp_odd).mp
    (Nat.not_even_iff_odd.mp (fun he => hnot2 (even_iff_two_dvd.mp he)))

lemma exists_sq_of_even_factorization {m : ℕ} (hm : m ≠ 0)
    (he : ∀ p ∈ m.primeFactors, Even (m.factorization p)) :
    ∃ b : ℕ, m = b ^ 2 := by
  refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2), ?_⟩
  rw [← Finset.prod_pow]
  have hcongr :
      ∏ p ∈ m.primeFactors, (p ^ (m.factorization p / 2)) ^ 2 =
        ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [← pow_mul]
    obtain ⟨t, ht⟩ := he p hp
    have hdiv : m.factorization p / 2 * 2 = m.factorization p := by omega
    rw [hdiv]
  rw [hcongr]
  have hself := Nat.prod_factorization_pow_eq_self hm
  simpa [Finsupp.prod, Nat.support_factorization] using hself.symm

lemma mul_geom_sum_eq (p d : ℕ) (hp : 1 ≤ p) :
    (p - 1) * (∑ i ∈ Finset.range d, p ^ i) = p ^ d - 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih, pow_succ']
    have h1 : 1 ≤ p ^ d := Nat.one_le_pow d p (by omega)
    have h2 : 1 ≤ p * p ^ d := Nat.mul_pos (by omega) h1
    zify [hp, h1, h2]
    ring

lemma no_prime_power_sol {k p r : ℕ} (_hk : 1 ≤ k) (hp : p.Prime) (hodd : Odd p) (hr : 1 ≤ r) :
    (2 ^ (k + 1) - 1) * (sigma 1 ((p ^ r) ^ 2) - (p ^ r) ^ 2) ≠ (p ^ r) ^ 2 - 1 := by
  have hpow : (p ^ r) ^ 2 = p ^ (2 * r) := by rw [← pow_mul, mul_comm]
  rw [hpow]
  have hsig : sigma 1 (p ^ (2 * r)) = (∑ i ∈ Finset.range (2 * r), p ^ i) + p ^ (2 * r) := by
    rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ]
  rw [hsig, Nat.add_sub_cancel]
  have hgeom : (p - 1) * (∑ i ∈ Finset.range (2 * r), p ^ i) = p ^ (2 * r) - 1 :=
    mul_geom_sum_eq p (2 * r) hp.one_le
  intro heq
  have hsum_pos : 0 < ∑ i ∈ Finset.range (2 * r), p ^ i := by
    have h0 : 0 ∈ Finset.range (2 * r) := Finset.mem_range.mpr (by omega)
    have hle : p ^ 0 ≤ ∑ i ∈ Finset.range (2 * r), p ^ i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one (by simpa using hle)
  have hmul : (2 ^ (k + 1) - 1) * (∑ i ∈ Finset.range (2 * r), p ^ i) =
      (p - 1) * (∑ i ∈ Finset.range (2 * r), p ^ i) := by
    rw [heq, hgeom]
  have hsub : 2 ^ (k + 1) - 1 = p - 1 := Nat.eq_of_mul_eq_mul_right hsum_pos hmul
  have h2ge : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by norm_num)
  have hp_eq : p = 2 ^ (k + 1) := by omega
  have heven_p : Even p := by
    rw [hp_eq, pow_succ]
    exact ⟨2 ^ k, by ring⟩
  exact Nat.not_even_iff_odd.mpr hodd heven_p

lemma self_le_sigma_one {m : ℕ} (hm : 1 ≤ m) : m ≤ sigma 1 m := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, Nat.ne_of_gt hm⟩)

theorem main : H1 → H2 → OMA.R_oeis_a237588_R1.H2 := by
  intro h1 h2 n heven hn1 hnotpow ha0
  have hn0 : n ≠ 0 := by omega
  set k := n.factorization 2
  have hk1 : 1 ≤ k := by
    have h2dvd : 2 ∣ n := even_iff_two_dvd.mp heven
    exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0 h2dvd
  have hpow_dvd : 2 ^ k ∣ n := Nat.ordProj_dvd n 2
  set m := n / 2 ^ k
  have hn_eq : 2 ^ k * m = n := Nat.mul_div_cancel' hpow_dvd
  have hm0 : m ≠ 0 := by
    intro hm0'
    rw [hm0', mul_zero] at hn_eq
    exact hn0 hn_eq.symm
  have h2notdvd : ¬ 2 ∣ m := by
    intro h2m
    have h2k1 : 2 ^ (k + 1) ∣ n := by
      rw [← hn_eq, pow_succ]
      exact mul_dvd_mul_left (2 ^ k) h2m
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn0).mp h2k1
    omega
  have hm_odd : Odd m := Nat.not_even_iff_odd.mp (fun he => h2notdvd (even_iff_two_dvd.mp he))
  have hm_gt1 : 1 < m := by
    by_contra hmle
    have hm1 : m = 1 := Nat.le_antisymm (Nat.not_lt.mp hmle) (Nat.pos_of_ne_zero hm0)
    rw [hm1, mul_one] at hn_eq
    exact hnotpow k hn_eq.symm
  have hcop : Nat.Coprime (2 ^ k) m := by
    refine Nat.Coprime.pow_left k ?_
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2notdvd
  have hsig_nat : sigma 1 n + 1 = 2 * n := by
    unfold a at ha0
    omega
  have hsig_mul : sigma 1 n = sigma 1 (2 ^ k) * sigma 1 m := by
    rw [← hn_eq]
    exact isMultiplicative_sigma.map_mul_of_coprime hcop
  have hsig2 : sigma 1 (2 ^ k) = 2 ^ (k + 1) - 1 := by
    have h := OMA.R_oeis_a237588_R1.sigma_two_pow k
    rw [pow_succ']
    omega
  have h2k1_ge : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by norm_num)
  have heq_m : (2 ^ (k + 1) - 1) * sigma 1 m + 1 = 2 ^ (k + 1) * m := by
    have h1' : (2 ^ (k + 1) - 1) * sigma 1 m + 1 = 2 * (2 ^ k * m) := by
      rw [← hsig2, ← hsig_mul, hn_eq]
      exact hsig_nat
    rw [h1', pow_succ', mul_assoc]
  have hsigm_odd : Odd (sigma 1 m) := by
    by_contra hnot
    have hev : Even (sigma 1 m) := Nat.even_or_odd (sigma 1 m) |>.resolve_right hnot
    obtain ⟨t, ht⟩ := hev
    have hev_rhs : Even (2 ^ (k + 1) * m) := by
      rw [pow_succ']
      exact ⟨2 ^ k * m, by ring⟩
    have hev_lhs : Even ((2 ^ (k + 1) - 1) * sigma 1 m) := by
      rw [ht]
      exact ⟨(2 ^ (k + 1) - 1) * t, by ring⟩
    rw [← heq_m] at hev_rhs
    obtain ⟨u, hu⟩ := hev_lhs
    obtain ⟨v, hv⟩ := hev_rhs
    omega
  obtain ⟨b, hmb⟩ := exists_sq_of_even_factorization hm0 (even_factorization_of_odd_sigma hm0 hm_odd hsigm_odd)
  rw [hmb] at hm_odd hm_gt1 heq_m
  have hb_odd : Odd b := by
    by_contra hnot
    have hb_ev : Even b := Nat.even_or_odd b |>.resolve_right hnot
    obtain ⟨t, ht⟩ := hb_ev
    have hsq_ev : Even (b ^ 2) := ⟨2 * t ^ 2, by rw [ht]; ring⟩
    exact Nat.not_even_iff_odd.mpr hm_odd hsq_ev
  have hb_gt1 : 1 < b := by
    by_contra hle
    have : b = 0 ∨ b = 1 := by omega
    rcases this with rfl | rfl <;> norm_num at hm_gt1
  have hle_sig : b ^ 2 ≤ sigma 1 (b ^ 2) := self_le_sigma_one (by nlinarith)
  have hb2_ge1 : 1 ≤ b ^ 2 := by nlinarith
  have hmain_eq : (2 ^ (k + 1) - 1) * (sigma 1 (b ^ 2) - b ^ 2) = b ^ 2 - 1 := by
    zify [h2k1_ge, hle_sig, hb2_ge1] at heq_m ⊢
    linarith
  have hcard_pos : 1 ≤ b.primeFactors.card := by
    have hne : b.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hb_gt1
    exact Finset.one_le_card.mpr hne
  by_cases hc1 : b.primeFactors.card = 1
  · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc1
    have hp_mem : p ∈ b.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_odd : Odd p := hb_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp_mem)
    have hb0 : b ≠ 0 := by omega
    have hr1 : 1 ≤ b.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hp_prime hb0 (Nat.dvd_of_mem_primeFactors hp_mem)
    have hb_pow : b = p ^ b.factorization p := by
      have hself := Nat.prod_factorization_pow_eq_self hb0
      simpa [Finsupp.prod, Nat.support_factorization, hp_eq] using hself.symm
    rw [hb_pow] at hmain_eq
    exact no_prime_power_sol hk1 hp_prime hp_odd hr1 hmain_eq
  · by_cases hc2 : b.primeFactors.card = 2
    · exact h1 k b hk1 hb_odd hc2 hmain_eq
    · exact h2 k b hk1 hb_odd (by omega) hmain_eq

end OMA.R_oeis_a237588_R1_H2_R1
