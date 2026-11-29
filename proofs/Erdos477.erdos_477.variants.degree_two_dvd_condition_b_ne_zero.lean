import FormalConjectures.ErdosProblems.«477»

-- Shorter proof of Erdos477.erdos_477.variants.degree_two_dvd_condition_b_ne_zero
-- Credit: @JonathanGehret

open Polynomial

theorem OMA.solution : type_of% @Erdos477.erdos_477.variants.degree_two_dvd_condition_b_ne_zero := by
  intro a b c ha hb _ F A
  by_contra h
  push Not at h
  have hfin : A.Finite := Set.Finite.of_finite_image (f := (· % (2 * b)))
    ((Set.finite_Ico 0 |2 * b|).subset (by rintro _ ⟨x, _, rfl⟩; exact ⟨Int.emod_nonneg x (by omega), Int.emod_lt_abs x (by omega)⟩))
    fun u hu v hv he => by
      obtain ⟨k, hk⟩ := Int.ModEq.dvd (show u ≡ v [ZMOD 2 * b] from he)
      obtain ⟨_, _, hp⟩ := h (u + F.eval k)
      have h1 := hp (u, F.eval k) ⟨⟨hu, k, rfl⟩, rfl⟩
      have h2 := hp (v, F.eval (-k)) ⟨⟨hv, -k, rfl⟩, by simp [F]; linarith⟩
      exact congrArg Prod.fst (h1.trans h2.symm)
  obtain ⟨L, hL⟩ := (hfin.image (4 * a * ·)).bddBelow
  obtain ⟨p, ⟨⟨hp, x, hx⟩, hz⟩, _⟩ := h (-a * (|L| + |4 * a * c| + b ^ 2 + 1))
  have hLu : L ≤ 4 * a * p.1 := hL ⟨p.1, hp, rfl⟩
  have hM : 0 ≤ |L| + |4 * a * c| + b ^ 2 + 1 := by positivity
  simp only [F, eval_add, eval_smul, eval_pow, eval_X, eval_C, smul_eq_mul] at hx
  have h4 := congrArg (4 * a * ·) hz
  rw [← hx] at h4
  nlinarith [sq_nonneg (2 * a * x + b),
    mul_nonneg (show 0 ≤ a ^ 2 - 1 by cases lt_or_gt_of_ne ha <;> nlinarith) hM,
    neg_le_abs L, neg_le_abs (4 * a * c)]
