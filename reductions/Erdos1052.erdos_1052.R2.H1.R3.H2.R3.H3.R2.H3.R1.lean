import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R2

-- Reduction Erdos1052.erdos_1052.R2.H1.R3.H2.R3.H3.R2.H3.R1 of step Erdos1052.erdos_1052.R2.H1.R3.H2.R3.H3.R2.H3
-- Credit: @JonathanGehret

/-!
# Denominator-gap reduction for Erdos1052.erdos_1052.R2.H1.R3.H2.R3.H3.R2.H3

We split the uniform relative gap `w * (1 + 1 / (D + 1)) <= 2` into two orthogonal arithmetic bounds
for unitary perfect numbers with fixed odd-powerful prefix product `c`:
- `H1`: uniform upper bound `n.factorization 2 <= A` on the 2-adic exponent;
- `H2`: uniform upper bound `prod_{p in S} p <= B` on the simple odd prime product.

Inside `main`, we partition `n.primeFactors \ (R \ U)` as `{2} U S`, clear the integer denominator
`M = 2 ^ v_2(n) * c * prod_{p in S} p` of `w`, deduce `2 - w >= 1 / M` from `w < 2`, and conclude
`w * (1 + 1 / (D + 1)) <= 2` with `D = 2 * 2 ^ A * c * B`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R2_H3_R1

/-- Uniform upper bound on the 2-adic exponent `n.factorization 2` for fixed prefix product `c`. -/
def H1 : Prop :=
  ∀ c : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    ∀ U : Finset ℕ, U ⊆ R → (∏ p ∈ U, p ^ n.factorization p) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      3 ≤ n.factorization 2 → (R \ U).card + U.card + 3 ≤ n.factorization 2 →
      let w := ∏ p ∈ n.primeFactors \ (R \ U), (1 + 1 / (p : ℚ) ^ n.factorization p)
      (∀ Y : ℕ, 3 ≤ Y → (∀ q ∈ R \ U, Y ^ 2 ≤ q ^ n.factorization q) →
        (2 : ℚ) ≤ w * (1 + 3 / (2 * (Y : ℚ) - 3))) →
      w < 2 →
      let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
      (16 / 9 : ℚ) ≤
        (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) →
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 →
      ∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p →
      n.factorization 2 ≤ A

/-- Uniform upper bound on the simple odd prime product `∏ p ∈ S, p` for fixed prefix product `c`. -/
def H2 : Prop :=
  ∀ c : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    ∀ U : Finset ℕ, U ⊆ R → (∏ p ∈ U, p ^ n.factorization p) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      3 ≤ n.factorization 2 → (R \ U).card + U.card + 3 ≤ n.factorization 2 →
      let w := ∏ p ∈ n.primeFactors \ (R \ U), (1 + 1 / (p : ℚ) ^ n.factorization p)
      (∀ Y : ℕ, 3 ≤ Y → (∀ q ∈ R \ U, Y ^ 2 ≤ q ^ n.factorization q) →
        (2 : ℚ) ≤ w * (1 + 3 / (2 * (Y : ℚ) - 3))) →
      w < 2 →
      let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
      (16 / 9 : ℚ) ≤
        (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) →
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 →
      ∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p →
      ∏ p ∈ S, p ≤ B

lemma prod_clear_denom (T : Finset ℕ) (e : ℕ → ℕ) (hpos : ∀ p ∈ T, 0 < p) :
    ((∏ p ∈ T, p ^ e p : ℕ) : ℚ) * (∏ p ∈ T, (1 + 1 / (p : ℚ) ^ e p)) =
      ((∏ p ∈ T, (p ^ e p + 1) : ℕ) : ℚ) := by
  push_cast
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp0 : (p : ℚ) ^ e p ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (hpos p hp).ne')
  field_simp [hp0]

lemma primeFactors_sdiff_eq {n : ℕ} (h2 : 2 ∈ n.primeFactors)
    {U : Finset ℕ}
    (hUR : U ⊆ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)) :
    n.primeFactors \ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) \ U) =
      insert 2 (U ∪ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) := by
  ext p
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
  constructor
  · rintro ⟨hp, hnot⟩
    by_cases hp2 : p = 2
    · exact Or.inl hp2
    · right
      by_cases hf1 : n.factorization p = 1
      · exact Or.inr ⟨hp, hp2, hf1⟩
      · left
        by_contra hpU
        exact hnot ⟨⟨hp, hp2, hf1⟩, hpU⟩
  · rintro (rfl | hpU | ⟨hp, hp2, hf1⟩)
    · exact ⟨h2, by simp⟩
    · have hpR := Finset.mem_filter.mp (hUR hpU)
      exact ⟨hpR.1, fun h => h.2 hpU⟩
    · exact ⟨hp, fun h => h.1.2.2 hf1⟩

lemma prod_kept_eq {n c : ℕ} (h2 : 2 ∈ n.primeFactors)
    {U : Finset ℕ}
    (hUR : U ⊆ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1))
    (hc : ∏ p ∈ U, p ^ n.factorization p = c) :
    ∏ p ∈ n.primeFactors \ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) \ U),
        p ^ n.factorization p =
      2 ^ n.factorization 2 * c *
        ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p := by
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  rw [primeFactors_sdiff_eq h2 hUR]
  have h2notUS : 2 ∉ U ∪ S := by
    simp only [Finset.mem_union, not_or]
    refine ⟨fun h => (Finset.mem_filter.mp (hUR h)).2.1 rfl, ?_⟩
    simp [S]
  have hdisj : Disjoint U S := by
    rw [Finset.disjoint_left]
    intro p hpU hpS
    exact (Finset.mem_filter.mp (hUR hpU)).2.2 (Finset.mem_filter.mp hpS).2.2
  rw [Finset.prod_insert h2notUS, Finset.prod_union hdisj, hc]
  have hS : ∏ p ∈ S, p ^ n.factorization p = ∏ p ∈ S, p := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  rw [hS, mul_assoc]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R2.H3 := by
  intro h1 h2 c
  obtain ⟨A, hA⟩ := h1 c
  obtain ⟨B, hB⟩ := h2 c
  refine ⟨2 * 2 ^ A * c * B, fun n hn h4 => ?_⟩
  dsimp only
  intro U hUR hc hord ha3 hcnt hcut hw h16 hlt2 hsubcrit
  have ha_le : n.factorization 2 ≤ A :=
    hA n hn h4 U hUR hc hord ha3 hcnt hcut hw h16 hlt2 hsubcrit
  have hS_le : ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p ≤ B :=
    hB n hn h4 U hUR hc hord ha3 hcnt hcut hw h16 hlt2 hsubcrit
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set T := n.primeFactors \ (R \ U)
  set w : ℚ := ∏ p ∈ T, (1 + 1 / (p : ℚ) ^ n.factorization p)
  have h2mem : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨Nat.prime_two, ?_, hn.2.ne'⟩
    exact Nat.dvd_of_factorization_pos (by omega)
  have hTpos : ∀ p ∈ T, 0 < p := fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos
  set M : ℕ := ∏ p ∈ T, p ^ n.factorization p
  set N : ℕ := ∏ p ∈ T, (p ^ n.factorization p + 1)
  have hMpos : 0 < M := Finset.prod_pos fun p hp => pow_pos (hTpos p hp) _
  have hMposQ : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hMpos
  have hclear : (M : ℚ) * w = (N : ℚ) := prod_clear_denom T n.factorization hTpos
  have hNlt : (N : ℚ) < ((2 * M : ℕ) : ℚ) := by
    push_cast
    rw [← hclear]
    nlinarith
  have hNle : N + 1 ≤ 2 * M := Nat.succ_le_of_lt (Nat.cast_lt.mp hNlt)
  have hgap : (M : ℚ) * w + 1 ≤ 2 * (M : ℚ) := by
    rw [hclear]
    exact_mod_cast hNle
  have hMeq : M = 2 ^ n.factorization 2 * c * ∏ p ∈ S, p := prod_kept_eq h2mem hUR hc
  have hpow_le : 2 ^ n.factorization 2 ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) ha_le
  have hMle : 2 * M ≤ 2 * 2 ^ A * c * B := by
    rw [hMeq]
    have h1' : 2 ^ n.factorization 2 * c ≤ 2 ^ A * c := Nat.mul_le_mul_right c hpow_le
    have h2' : 2 ^ n.factorization 2 * c * ∏ p ∈ S, p ≤ 2 ^ A * c * B :=
      Nat.mul_le_mul h1' hS_le
    have h3' : 2 * (2 ^ n.factorization 2 * c * ∏ p ∈ S, p) ≤ 2 * (2 ^ A * c * B) :=
      Nat.mul_le_mul_left 2 h2'
    linarith
  set D : ℕ := 2 * 2 ^ A * c * B
  have hDpos : (0 : ℚ) < (D : ℚ) + 1 := by positivity
  have h2Mle : (2 : ℚ) * (M : ℚ) ≤ (D : ℚ) + 1 := by
    have : 2 * M ≤ D + 1 := by omega
    exact_mod_cast this
  have hw_nonneg : 0 ≤ w := Finset.prod_nonneg fun p hp => by
    have : (0 : ℚ) < (p : ℚ) ^ n.factorization p :=
      pow_pos (Nat.cast_pos.mpr (hTpos p hp)) _
    positivity
  have hstep : w / ((D : ℚ) + 1) ≤ 1 / (M : ℚ) := by
    rw [div_le_div_iff₀ hDpos hMposQ]
    nlinarith
  have hgap' : w + 1 / (M : ℚ) ≤ 2 := by
    have hdiv : ((M : ℚ) * w + 1) / (M : ℚ) ≤ (2 * (M : ℚ)) / (M : ℚ) :=
      div_le_div_of_nonneg_right hgap hMposQ.le
    have hMne : (M : ℚ) ≠ 0 := hMposQ.ne'
    rw [add_div, mul_div_cancel_left₀ _ hMne, mul_div_cancel_right₀ _ hMne] at hdiv
    exact hdiv
  calc
    w * (1 + 1 / ((D : ℚ) + 1)) = w + w / ((D : ℚ) + 1) := by ring
    _ ≤ w + 1 / (M : ℚ) := by linarith
    _ ≤ 2 := hgap'

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R2_H3_R1
