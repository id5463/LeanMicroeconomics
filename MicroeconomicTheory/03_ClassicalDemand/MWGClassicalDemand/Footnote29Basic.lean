/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import MWGClassicalDemand.Footnote29Utility

/-! Global Walrasian demand for the Footnote 29 example. -/

namespace MWG.ClassicalDemand

open MWG.ConsumerChoice Kreps.PreferenceProperties Filter Topology Asymptotics

theorem fn29_dotProduct (p x : Fin 3 → ℝ) :
    p ⬝ᵥ x = p 0 * x 0 + p 1 * x 1 + p 2 * x 2 := by
  simp [dotProduct, Fin.sum_univ_three]

@[simp] theorem fn29_vec3_zero (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 0 = a := rfl
@[simp] theorem fn29_vec3_one (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 1 = b := rfl
@[simp] theorem fn29_vec3_two (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl

/-- In the corner regime (`w ≤ w*(p)`), the demand is the corner bundle. -/
theorem fn29Demand_corner {α β : ℝ} {p : Fin 3 → ℝ} {w : ℝ}
    (hw : w ≤ fn29CritWealth α β p) :
    fn29Demand α β p w =
      ![2 * α * w / ((1 + α) * p 0), (1 - α) * w / ((1 + α) * p 1), 0] := by
  simp [fn29Demand, hw]

/-- In the interior regime (`w*(p) ≤ w`), the demand is the interior bundle. -/
theorem fn29Demand_interior {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) {w : ℝ}
    (hw : fn29CritWealth α β p ≤ w) :
    fn29Demand α β p w =
      ![α * fn29FullIncome β p w / p 0, β ^ 2 * p 2 ^ 2 / p 1 ^ 2,
        (1 - α) * fn29FullIncome β p w / p 2 - 2 * β ^ 2 * p 2 / p 1] := by
  rcases hw.lt_or_eq with hlt | heq
  · simp [fn29Demand, not_le.mpr hlt]
  · subst w
    have h1 : 0 < 1 - α := by linarith
    have h2 : 0 < 1 + α := by linarith
    have hp1 := hp 1
    have hp2 := hp 2
    have hw0 := fn29CritWealth_pos hα0 hα1 hβ hp
    rw [fn29Demand_corner le_rfl]
    funext l
    fin_cases l <;> simp [fn29FullIncome, fn29CritWealth]
    all_goals field_simp [h1.ne', h2.ne', hp1.ne', hp2.ne'] <;> ring

/-- At `w = 0`, the demand is `0`. -/
theorem fn29Demand_zero_wealth {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) : fn29Demand α β p 0 = 0 := by
  rw [fn29Demand_corner (le_of_lt (fn29CritWealth_pos hα0 hα1 hβ hp))]
  funext l
  fin_cases l <;> simp

/-- The demanded bundle is nonnegative and exhausts wealth (`p ≫ 0`, `w ≥ 0`). -/
theorem fn29Demand_mem_budgetSet {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) {w : ℝ} (hw : 0 ≤ w) :
    fn29Demand α β p w ∈ budgetSet p w ∧
      p ⬝ᵥ fn29Demand α β p w = w := by
  have h1 : 0 < 1 - α := by linarith
  have h2 : 0 < 1 + α := by linarith
  have hp0 := hp 0
  have hp1 := hp 1
  have hp2 := hp 2
  by_cases hc : w ≤ fn29CritWealth α β p
  · rw [fn29Demand_corner hc]
    have hdot : p ⬝ᵥ ![2 * α * w / ((1 + α) * p 0), (1 - α) * w / ((1 + α) * p 1), 0] = w := by
      rw [fn29_dotProduct]
      simp only [fn29_vec3_zero, fn29_vec3_one, fn29_vec3_two]
      field_simp [h2.ne', hp0.ne', hp1.ne'] <;> ring
    refine ⟨⟨fun l => ?_, hdot.le⟩, hdot⟩
    fin_cases l
    · simp only [Fin.zero_eta, Fin.isValue, fn29_vec3_zero]
      exact div_nonneg (mul_nonneg (by positivity) hw) (mul_nonneg (by positivity) hp0.le)
    · simp only [Fin.mk_one, Fin.isValue, fn29_vec3_one]
      exact div_nonneg (mul_nonneg h1.le hw) (mul_nonneg (by positivity) hp1.le)
    · simp only [Fin.isValue, fn29_vec3_two]
      exact le_rfl
  · rw [fn29Demand_interior hα0 hα1 hβ hp (le_of_not_ge hc)]
    have hw' : (1 + α) / (1 - α) * (β ^ 2 * p 2 ^ 2 / p 1) ≤ w := le_of_not_ge hc
    have hx2 : 0 ≤ (1 - α) * fn29FullIncome β p w / p 2 - 2 * β ^ 2 * p 2 / p 1 := by
      rw [sub_nonneg, div_le_div_iff₀ hp1 hp2]
      unfold fn29FullIncome
      have hβ2 : 0 ≤ β ^ 2 * p 2 ^ 2 / p 1 :=
        div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hp1.le
      have hmul := mul_le_mul_of_nonneg_right hw' (mul_nonneg hp1.le hp2.le)
      field_simp [h1.ne', h2.ne', hp1.ne', hp2.ne'] at hmul ⊢
      nlinarith
    have hdot : p ⬝ᵥ ![α * fn29FullIncome β p w / p 0, β ^ 2 * p 2 ^ 2 / p 1 ^ 2,
        (1 - α) * fn29FullIncome β p w / p 2 - 2 * β ^ 2 * p 2 / p 1] = w := by
      rw [fn29_dotProduct]
      simp only [fn29_vec3_zero, fn29_vec3_one, fn29_vec3_two, fn29FullIncome]
      field_simp [hα0.ne', h1.ne', hp0.ne', hp1.ne', hp2.ne'] <;> ring
    refine ⟨⟨fun l => ?_, hdot.le⟩, hdot⟩
    fin_cases l
    · simp only [Fin.zero_eta, Fin.isValue, fn29_vec3_zero]
      exact div_nonneg (mul_nonneg hα0.le
        (add_nonneg hw (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hp1.le))) hp0.le
    · simp only [Fin.mk_one, Fin.isValue, fn29_vec3_one]
      exact div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    · simp only [Fin.isValue, fn29_vec3_two]
      exact hx2

/-- For `w > 0`, the demanded bundle has `x₀ > 0`, `x₁ > 0` and `x̃ = x₂ + 2β√x₁ > 0`. -/
theorem fn29Demand_pos_parts {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) {w : ℝ} (hw : 0 < w) :
    0 < fn29Demand α β p w 0 ∧ 0 < fn29Demand α β p w 1 ∧
      0 < fn29Demand α β p w 2 + 2 * β * Real.sqrt (fn29Demand α β p w 1) := by
  have h1 : 0 < 1 - α := by linarith
  have h2 : 0 < 1 + α := by linarith
  have hp0 := hp 0
  have hp1 := hp 1
  have hp2 := hp 2
  by_cases hc : w ≤ fn29CritWealth α β p
  · rw [fn29Demand_corner hc]
    simp only [fn29_vec3_zero, fn29_vec3_one, fn29_vec3_two]
    refine ⟨div_pos (mul_pos (by positivity) hw) (mul_pos (by positivity) hp0),
      div_pos (mul_pos h1 hw) (mul_pos (by positivity) hp1), ?_⟩
    have hs : 0 < Real.sqrt ((1 - α) * w / ((1 + α) * p 1)) :=
      Real.sqrt_pos.2 (div_pos (mul_pos h1 hw) (mul_pos (by positivity) hp1))
    exact add_pos_of_nonneg_of_pos (by simp) (mul_pos (by positivity) hs)
  · rw [fn29Demand_interior hα0 hα1 hβ hp (le_of_not_ge hc)]
    have hw' : (1 + α) / (1 - α) * (β ^ 2 * p 2 ^ 2 / p 1) ≤ w := le_of_not_ge hc
    have hW : 0 < fn29FullIncome β p w := by
      unfold fn29FullIncome
      exact add_pos_of_pos_of_nonneg hw
        (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hp1.le)
    have hx2 : 0 ≤ (1 - α) * fn29FullIncome β p w / p 2 - 2 * β ^ 2 * p 2 / p 1 := by
      rw [sub_nonneg, div_le_div_iff₀ hp1 hp2]
      unfold fn29FullIncome
      have hmul := mul_le_mul_of_nonneg_right hw' (mul_nonneg hp1.le hp2.le)
      field_simp [h1.ne', h2.ne', hp1.ne', hp2.ne'] at hmul ⊢
      nlinarith
    simp only [fn29_vec3_zero, fn29_vec3_one, fn29_vec3_two]
    refine ⟨div_pos (mul_pos hα0 hW) hp0,
      div_pos (mul_pos (sq_pos_of_pos hβ) (sq_pos_of_pos hp2)) (sq_pos_of_pos hp1), ?_⟩
    have hs : 0 < Real.sqrt (β ^ 2 * p 2 ^ 2 / p 1 ^ 2) :=
      Real.sqrt_pos.2 (div_pos (mul_pos (sq_pos_of_pos hβ) (sq_pos_of_pos hp2)) (sq_pos_of_pos hp1))
    have hpos : 0 < 2 * β * Real.sqrt (β ^ 2 * p 2 ^ 2 / p 1 ^ 2) := mul_pos (by positivity) hs
    linarith

/-- Square root of the second coordinate of the demanded bundle. -/
theorem fn29Demand_sqrt_one {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) {w : ℝ} (hw : 0 < w) :
    Real.sqrt (fn29Demand α β p w 1) =
      if w ≤ fn29CritWealth α β p then
        Real.sqrt ((1 - α) * w / ((1 + α) * p 1))
      else β * p 2 / p 1 := by
  have hp1 := hp 1
  have hp2 := hp 2
  by_cases hc : w ≤ fn29CritWealth α β p
  · rw [ite_eq_left hc, fn29Demand_corner hc]
  · rw [ite_eq_right hc, fn29Demand_interior hα0 hα1 hβ hp (le_of_not_ge hc)]
    simp only [fn29_vec3_one]
    rw [Real.sqrt_eq_iff_eq_sq (by positivity)
      (div_nonneg (mul_nonneg hβ.le hp2.le) hp1.le)]
    field_simp [hp1.ne'] <;> ring

/-- Unified logarithmic tangent inequality at the candidate optimum `x* = fn29Demand p w`:
for any `y ∈ ℝ³_+` with `y₀ > 0` and `ỹ = y₂ + 2β√y₁ > 0`,
`log u(y) - log u(x*) ≤ α/x₀* (y₀ - x₀*) + (1-α)/x̃* (y₂ - x₂*) +
  ((1-α)β)/(x̃* √x₁*) (y₁ - x₁*)`. -/
theorem fn29_log_sub_log_le {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) {w : ℝ} (hw : 0 < w)
    {y : Fin 3 → ℝ} (hy : y ∈ nonnegOrthant 3) (hy0 : 0 < y 0)
    (hyg : 0 < y 2 + 2 * β * Real.sqrt (y 1)) :
    Real.log (fn29Utility α β y) - Real.log (fn29Utility α β (fn29Demand α β p w)) ≤
      α / fn29Demand α β p w 0 * (y 0 - fn29Demand α β p w 0) +
        (1 - α) / (fn29Demand α β p w 2 + 2 * β * Real.sqrt (fn29Demand α β p w 1)) *
          (y 2 - fn29Demand α β p w 2) +
        ((1 - α) * β) /
          ((fn29Demand α β p w 2 + 2 * β * Real.sqrt (fn29Demand α β p w 1)) *
            Real.sqrt (fn29Demand α β p w 1)) *
          (y 1 - fn29Demand α β p w 1) := by
  obtain ⟨hx0, hx1, hxg⟩ := fn29Demand_pos_parts hα0 hα1 hβ hp hw
  have h1 : 0 < 1 - α := by linarith
  have hsx : 0 < Real.sqrt (fn29Demand α β p w 1) := Real.sqrt_pos.2 hx1
  have hsy : 0 ≤ Real.sqrt (y 1) := Real.sqrt_nonneg _
  have ht0 : 0 < fn29Utility α β (fn29Demand α β p w) := by
    exact mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.rpow_pos_of_pos hxg _)
  have hlogx : Real.log (fn29Utility α β (fn29Demand α β p w)) =
      α * Real.log (fn29Demand α β p w 0) +
        (1 - α) * Real.log (fn29Demand α β p w 2 +
          2 * β * Real.sqrt (fn29Demand α β p w 1)) := by
    unfold fn29Utility
    rw [Real.log_mul (Real.rpow_pos_of_pos hx0 _).ne' (Real.rpow_pos_of_pos hxg _).ne',
      Real.log_rpow hx0, Real.log_rpow hxg]
  have hlogy : Real.log (fn29Utility α β y) =
      α * Real.log (y 0) + (1 - α) * Real.log (y 2 + 2 * β * Real.sqrt (y 1)) := by
    unfold fn29Utility
    rw [Real.log_mul (Real.rpow_pos_of_pos hy0 _).ne' (Real.rpow_pos_of_pos hyg _).ne',
      Real.log_rpow hy0, Real.log_rpow hyg]
  have h0 := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
  rw [Real.log_div hy0.ne' hx0.ne'] at h0
  have hg := Real.log_le_sub_one_of_pos (div_pos hyg hxg)
  rw [Real.log_div hyg.ne' hxg.ne'] at hg
  have htan := (sq_tangent (a := Real.sqrt (fn29Demand α β p w 1))
    (b := y 1) (hy 1)).1
  rw [Real.sq_sqrt hx1.le] at htan
  have htan' : 2 * β * Real.sqrt (y 1) - 2 * β * Real.sqrt (fn29Demand α β p w 1) ≤
      β / Real.sqrt (fn29Demand α β p w 1) * (y 1 - fn29Demand α β p w 1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hsx]
    nlinarith [Real.sq_sqrt hx1.le]
  have e0 : α / fn29Demand α β p w 0 * (y 0 - fn29Demand α β p w 0) =
      α * (y 0 / fn29Demand α β p w 0 - 1) := by
    field_simp
  have eg : (1 - α) / (fn29Demand α β p w 2 + 2 * β * Real.sqrt (fn29Demand α β p w 1)) *
      (y 2 - fn29Demand α β p w 2) +
      ((1 - α) * β) /
        ((fn29Demand α β p w 2 + 2 * β * Real.sqrt (fn29Demand α β p w 1)) *
          Real.sqrt (fn29Demand α β p w 1)) *
        (y 1 - fn29Demand α β p w 1) =
      (1 - α) / (fn29Demand α β p w 2 + 2 * β * Real.sqrt (fn29Demand α β p w 1)) *
        ((y 2 - fn29Demand α β p w 2) +
          β / Real.sqrt (fn29Demand α β p w 1) * (y 1 - fn29Demand α β p w 1)) := by
    field_simp [hxg.ne', hsx.ne'] <;> ring
  have hstep : (y 2 + 2 * β * Real.sqrt (y 1)) /
      (fn29Demand α β p w 2 + 2 * β * Real.sqrt (fn29Demand α β p w 1)) - 1 ≤
      ((y 2 - fn29Demand α β p w 2) +
        β / Real.sqrt (fn29Demand α β p w 1) * (y 1 - fn29Demand α β p w 1)) /
        (fn29Demand α β p w 2 + 2 * β * Real.sqrt (fn29Demand α β p w 1)) := by
    rw [div_sub' hxg.ne', mul_one, div_le_div_iff_of_pos_right hxg]
    linarith [htan']
  rw [hlogx, hlogy, e0]
  have hmul0 := mul_le_mul_of_nonneg_left h0 hα0.le
  have hmulg := mul_le_mul_of_nonneg_left (hg.trans hstep) h1.le
  rw [← mul_div_assoc] at hmulg
  linarith [eg]

/-- Corner coefficient bound: for `0 < w ≤ w*(p)`, the coefficient of `y₂` in the tangent
inequality is at most `(1+α)p₂/(2w)`. -/
theorem fn29_corner_coeff_le {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) {w : ℝ} (hw : 0 < w)
    (hc : w ≤ fn29CritWealth α β p) :
    (1 - α) / (2 * β * Real.sqrt ((1 - α) * w / ((1 + α) * p 1))) ≤
      (1 + α) * p 2 / (2 * w) := by
  have h1 : 0 < 1 - α := by linarith
  have h2 : 0 < 1 + α := by linarith
  have hp1 := hp 1
  have hp2 := hp 2
  set s := Real.sqrt ((1 - α) * w / ((1 + α) * p 1)) with hs
  have hs0 : 0 < s :=
    Real.sqrt_pos.2 (div_pos (mul_pos h1 hw) (mul_pos (by positivity) hp1))
  have hsq : s ^ 2 = (1 - α) * w / ((1 + α) * p 1) :=
    Real.sq_sqrt (div_nonneg (mul_nonneg h1.le hw.le) (mul_nonneg (by positivity) hp1.le))
  rw [div_le_div_iff₀ (by positivity : 0 < 2 * β * s) (by positivity : 0 < 2 * w)]
  have hstep : (1 - α) * w ≤ (1 + α) * β * p 2 * s := by
    rw [← sq_le_sq₀ (mul_nonneg h1.le hw.le)
      (mul_nonneg (mul_nonneg (mul_nonneg h2.le hβ.le) hp2.le) hs0.le)]
    have hsq' : ((1 + α) * β * p 2 * s) ^ 2 =
        (1 + α) ^ 2 * β ^ 2 * p 2 ^ 2 * ((1 - α) * w / ((1 + α) * p 1)) := by
      rw [mul_pow, hsq]
      ring
    rw [hsq']
    have hws : w ≤ (1 + α) / (1 - α) * (β ^ 2 * p 2 ^ 2 / p 1) := hc
    have hcancel : (1 + α) ^ 2 * β ^ 2 * p 2 ^ 2 * ((1 - α) * w / ((1 + α) * p 1)) =
        ((1 + α) * (1 - α) * β ^ 2 * p 2 ^ 2 / p 1) * w := by
      field_simp [h1.ne', h2.ne', hp1.ne'] <;> ring
    rw [hcancel]
    have hmul := mul_le_mul_of_nonneg_right hws (mul_nonneg h1.le hp1.le)
    field_simp [h1.ne', h2.ne', hp1.ne'] at hmul ⊢
    nlinarith
  linarith

/-- Global optimality of `fn29Demand` in the UMP. -/
theorem fn29Utility_le_demand {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) {w : ℝ} (hw : 0 ≤ w)
    {y : Fin 3 → ℝ} (hy : y ∈ budgetSet p w) :
    fn29Utility α β y ≤ fn29Utility α β (fn29Demand α β p w) := by
  have h1 : 0 < 1 - α := by linarith
  have h2 : 0 < 1 + α := by linarith
  have hp0 := hp 0
  have hp1 := hp 1
  have hp2 := hp 2
  have hy0nn := hy.1 0
  have hy1nn := hy.1 1
  have hy2nn := hy.1 2
  rcases hw.lt_or_eq with hw0 | hw0
  · obtain ⟨hx0, hx1, hxg⟩ := fn29Demand_pos_parts hα0 hα1 hβ hp hw0
    have ht0 : 0 < fn29Utility α β (fn29Demand α β p w) :=
      mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.rpow_pos_of_pos hxg _)
    by_cases hy0 : y 0 = 0
    · have : fn29Utility α β y = 0 := by
        simp [fn29Utility, hy0, Real.zero_rpow hα0.ne']
      rw [this]
      exact ht0.le
    · have hy0' : 0 < y 0 := lt_of_le_of_ne hy0nn (Ne.symm hy0)
      by_cases hyg : y 2 + 2 * β * Real.sqrt (y 1) = 0
      · have : fn29Utility α β y = 0 := by
          simp [fn29Utility, hyg, Real.zero_rpow h1.ne']
        rw [this]
        exact ht0.le
      · have hyg' : 0 < y 2 + 2 * β * Real.sqrt (y 1) :=
          lt_of_le_of_ne (add_nonneg hy2nn (mul_nonneg (by positivity) (Real.sqrt_nonneg _)))
            (Ne.symm hyg)
        have htan := fn29_log_sub_log_le hα0 hα1 hβ hp hw0 hy.1 hy0' hyg'
        have hpy : p 0 * y 0 + p 1 * y 1 + p 2 * y 2 ≤ w := by
          simpa [fn29_dotProduct] using hy.2
        have hty : 0 < fn29Utility α β y :=
          mul_pos (Real.rpow_pos_of_pos hy0' _) (Real.rpow_pos_of_pos hyg' _)
        by_cases hc : w ≤ fn29CritWealth α β p
        · -- Corner regime: multiply the tangent inequality by `2w > 0` to clear denominators.
          simp only [fn29Demand_corner hc, fn29_vec3_zero, fn29_vec3_one, fn29_vec3_two,
            add_zero] at htan
          have hc2 := fn29_corner_coeff_le hα0 hα1 hβ hp hw0 hc
          set s := Real.sqrt ((1 - α) * w / ((1 + α) * p 1)) with hs
          have hs0 : 0 < s :=
            Real.sqrt_pos.2 (div_pos (mul_pos h1 hw0) (mul_pos (by positivity) hp1))
          have hsq : s * s = (1 - α) * w / ((1 + α) * p 1) :=
            Real.mul_self_sqrt
              (div_nonneg (mul_nonneg h1.le hw0.le) (mul_nonneg (by positivity) hp1.le))
          have hc0 : α / (2 * α * w / ((1 + α) * p 0)) * (y 0 - 2 * α * w / ((1 + α) * p 0)) =
              (1 + α) * p 0 / (2 * w) * y 0 - (1 + α) / 2 := by
            field_simp [hα0.ne', hw0.ne', h2.ne'] <;> ring
          have hden : 2 * β * s * s = 2 * β * ((1 - α) * w / ((1 + α) * p 1)) := by
            rw [← mul_assoc, hsq]
          have hc1 : (1 - α) * β / (2 * β * s * s) * (y 1 - (1 - α) * w / ((1 + α) * p 1)) =
              (1 + α) * p 1 / (2 * w) * y 1 - (1 - α) / 2 := by
            rw [hden]
            field_simp [hw0.ne', h1.ne', h2.ne', hβ.ne', hp1.ne'] <;> ring
          have hc2' : (1 - α) / (2 * β * s) * y 2 ≤ (1 + α) * p 2 / (2 * w) * y 2 :=
            mul_le_mul_of_nonneg_right hc2 hy2nn
          have hsum : Real.log (fn29Utility α β y) -
              Real.log (fn29Utility α β (fn29Demand α β p w)) ≤ 0 := by
            have h1' := mul_le_mul_of_nonneg_right hc0.le (show (0 : ℝ) ≤ 2 * w by positivity)
            have h2' := mul_le_mul_of_nonneg_right hc1.le (show (0 : ℝ) ≤ 2 * w by positivity)
            have h3' := mul_le_mul_of_nonneg_right hc2' (show (0 : ℝ) ≤ 2 * w by positivity)
            have ht' := mul_le_mul_of_nonneg_right htan (show (0 : ℝ) ≤ 2 * w by positivity)
            field_simp [hs0.ne', hw0.ne', hα0.ne', h1.ne', h2.ne', hβ.ne'] at h1' h2' h3' ht'
            linarith
          exact (Real.log_le_log_iff hty ht0).mp (by linarith)
        · -- Interior regime: all three coefficients equal `p_l / W`.
          have hw' : fn29CritWealth α β p ≤ w := le_of_not_ge hc
          simp only [fn29Demand_interior hα0 hα1 hβ hp hw', fn29_vec3_zero, fn29_vec3_one,
            fn29_vec3_two] at htan
          have hW : 0 < fn29FullIncome β p w := by
            unfold fn29FullIncome
            exact add_pos_of_pos_of_nonneg hw0
              (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hp1.le)
          have hWne : fn29FullIncome β p w ≠ 0 := hW.ne'
          have hs : Real.sqrt (β ^ 2 * p 2 ^ 2 / p 1 ^ 2) = β * p 2 / p 1 := by
            rw [Real.sqrt_eq_iff_eq_sq (by positivity)
              (div_nonneg (mul_nonneg hβ.le hp2.le) hp1.le)]
            field_simp [hp1.ne'] <;> ring
          rw [hs] at htan
          have hg : (1 - α) * fn29FullIncome β p w / p 2 - 2 * β ^ 2 * p 2 / p 1 +
              2 * β * (β * p 2 / p 1) = (1 - α) * fn29FullIncome β p w / p 2 := by
            field_simp [hp1.ne', hp2.ne'] <;> ring
          rw [hg] at htan
          have hc0 : α / (α * fn29FullIncome β p w / p 0) *
              (y 0 - α * fn29FullIncome β p w / p 0) =
              p 0 / fn29FullIncome β p w * y 0 - α := by
            field_simp [hα0.ne', hWne, hp0.ne'] <;> ring
          have hc1 : (1 - α) * β / ((1 - α) * fn29FullIncome β p w / p 2 * (β * p 2 / p 1)) *
              (y 1 - β ^ 2 * p 2 ^ 2 / p 1 ^ 2) =
              p 1 / fn29FullIncome β p w * y 1 - (1 - α) := by
            field_simp [h1.ne', hβ.ne', hWne, hp1.ne', hp2.ne'] <;> ring
          have hc2 : (1 - α) / ((1 - α) * fn29FullIncome β p w / p 2) *
              (y 2 - β ^ 2 * p 2 ^ 2 / p 1 ^ 2) =
              p 2 / fn29FullIncome β p w * y 2 -
                p 2 * (β ^ 2 * p 2 ^ 2 / p 1 ^ 2) / fn29FullIncome β p w := by
            field_simp [h1.ne', hWne, hp1.ne', hp2.ne'] <;> ring
          have hsum : Real.log (fn29Utility α β y) -
              Real.log (fn29Utility α β (fn29Demand α β p w)) ≤ 0 := by
            have hWw : p 0 * (α * fn29FullIncome β p w / p 0) +
                p 1 * (β ^ 2 * p 2 ^ 2 / p 1 ^ 2) +
                p 2 * ((1 - α) * fn29FullIncome β p w / p 2 - 2 * β ^ 2 * p 2 / p 1) = w := by
              unfold fn29FullIncome
              field_simp [hp0.ne', hp1.ne', hp2.ne'] <;> ring
            have ht' := mul_le_mul_of_nonneg_right htan hW.le
            field_simp [hα0.ne', h1.ne', hβ.ne', hWne, hp0.ne', hp1.ne', hp2.ne'] at hc0 hc1 hc2 ht'
            linarith
          exact (Real.log_le_log_iff hty ht0).mp (by linarith)
  · -- Zero wealth: the budget set is `{0}`.
    subst w
    rw [budgetSet_zero_wealth hp, Set.mem_singleton_iff] at hy
    subst hy
    rw [fn29Demand_zero_wealth hα0 hα1 hβ hp]

/-- Global uniqueness of the Walrasian demand: `x(p, w) = {fn29Demand p w}` for `p ≫ 0`,
`w ≥ 0`. -/
theorem fn29_walrasianDemand_eq {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) {w : ℝ} (hw : 0 ≤ w) :
    walrasianDemand (fn29Utility α β) p w = {fn29Demand α β p w} := by
  ext y
  rw [mem_walrasianDemand_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hy, hmax⟩
    obtain ⟨hxB, hxw⟩ := fn29Demand_mem_budgetSet hα0 hα1 hβ hp hw
    have hle := hmax _ hxB
    have hge := fn29Utility_le_demand hα0 hα1 hβ hp hw hy
    have heq : fn29Utility α β y = fn29Utility α β (fn29Demand α β p w) :=
      le_antisymm hge hle
    rcases hw.lt_or_eq with hw0 | hw0
    · -- Positive wealth: equality in all tangent inequalities forces `y = x*`.
      obtain ⟨hx0, hx1, hxg⟩ := fn29Demand_pos_parts hα0 hα1 hβ hp hw0
      have ht0 : 0 < fn29Utility α β (fn29Demand α β p w) :=
        mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.rpow_pos_of_pos hxg _)
      have hy0 : 0 < y 0 := by
        by_contra h
        push Not at h
        have hy0' : y 0 = 0 := le_antisymm h (hy.1 0)
        have hzero : fn29Utility α β y = 0 := by
          simp [fn29Utility, hy0', Real.zero_rpow hα0.ne']
        rw [hzero] at heq
        linarith
      have hyg : 0 < y 2 + 2 * β * Real.sqrt (y 1) := by
        by_contra h
        push Not at h
        have h1 : 0 < 1 - α := by linarith
        have hg : y 2 + 2 * β * Real.sqrt (y 1) = 0 :=
          le_antisymm h (add_nonneg (hy.1 2) (mul_nonneg (by positivity) (Real.sqrt_nonneg _)))
        have hzero : fn29Utility α β y = 0 := by
          simp [fn29Utility, hg, Real.zero_rpow h1.ne']
        rw [hzero] at heq
        linarith
      have htan := fn29_log_sub_log_le hα0 hα1 hβ hp hw0 hy.1 hy0 hyg
      rw [heq, sub_self] at htan
      have hpy : p 0 * y 0 + p 1 * y 1 + p 2 * y 2 ≤ w := by
        simpa [fn29_dotProduct] using hy.2
      have h1 : 0 < 1 - α := by linarith
      have h2 : 0 < 1 + α := by linarith
      have hp0 := hp 0
      have hp1 := hp 1
      have hp2 := hp 2
      set x0 := fn29Demand α β p w 0 with hx0def
      set x1 := fn29Demand α β p w 1 with hx1def
      set x2 := fn29Demand α β p w 2 with hx2def
      set xg := x2 + 2 * β * Real.sqrt x1 with hxgdef
      set yg := y 2 + 2 * β * Real.sqrt (y 1) with hygdef
      have hx0' : 0 < x0 := hx0
      have hx1' : 0 < x1 := hx1
      have hxg' : 0 < xg := hxg
      have hsx : 0 < Real.sqrt x1 := Real.sqrt_pos.2 hx1'
      have hsy : 0 ≤ Real.sqrt (y 1) := Real.sqrt_nonneg _
      have hlog0 : Real.log (y 0) - Real.log x0 ≤ y 0 / x0 - 1 := by
        have h := Real.log_le_sub_one_of_pos (div_pos hy0 hx0')
        rwa [Real.log_div hy0.ne' hx0'.ne'] at h
      have hlogg : Real.log yg - Real.log xg ≤ yg / xg - 1 := by
        have h := Real.log_le_sub_one_of_pos (div_pos hyg hxg')
        rwa [Real.log_div hyg.ne' hxg'.ne'] at h
      have htan1 : 2 * β * Real.sqrt (y 1) - 2 * β * Real.sqrt x1 ≤
          β / Real.sqrt x1 * (y 1 - x1) := by
        have h := (sq_tangent (a := Real.sqrt x1) (b := y 1) (hy.1 1)).1
        rw [Real.sq_sqrt hx1'.le] at h
        rw [div_mul_eq_mul_div, le_div_iff₀ hsx]
        nlinarith [Real.sq_sqrt hx1'.le]
      have hstep : yg / xg - 1 ≤
          ((y 2 - x2) + β / Real.sqrt x1 * (y 1 - x1)) / xg := by
        rw [div_sub' hxg'.ne', mul_one, div_le_div_iff_of_pos_right hxg']
        linarith [htan1]
      have hlogx : Real.log (fn29Utility α β (fn29Demand α β p w)) =
          α * Real.log x0 + (1 - α) * Real.log xg := by
        unfold fn29Utility
        rw [Real.log_mul (Real.rpow_pos_of_pos hx0' _).ne' (Real.rpow_pos_of_pos hxg' _).ne',
          Real.log_rpow hx0', Real.log_rpow hxg']
      have hlogy : Real.log (fn29Utility α β y) =
          α * Real.log (y 0) + (1 - α) * Real.log yg := by
        unfold fn29Utility
        rw [Real.log_mul (Real.rpow_pos_of_pos hy0 _).ne' (Real.rpow_pos_of_pos hyg _).ne',
          Real.log_rpow hy0, Real.log_rpow hyg]
      have hlogeq : α * (Real.log (y 0) - Real.log x0) +
          (1 - α) * (Real.log yg - Real.log xg) = 0 := by
        have hlogy' := hlogy
        rw [heq, hlogx] at hlogy'
        linarith
      have hsum0 : α * (y 0 / x0 - 1) + (1 - α) * (yg / xg - 1) ≤ 0 := by
        have ht' := mul_le_mul_of_nonneg_right htan (show (0 : ℝ) ≤ 1 by norm_num)
        rw [hlogx, hlogy] at ht'
        have h0' := mul_le_mul_of_nonneg_left hlog0 hα0.le
        have hg' := mul_le_mul_of_nonneg_left hstep h1.le
        have e0 : α / x0 * (y 0 - x0) = α * (y 0 / x0 - 1) := by field_simp [hx0'.ne']
        have eg : (1 - α) / xg * (y 2 - x2) + ((1 - α) * β) / (xg * Real.sqrt x1) * (y 1 - x1) =
            (1 - α) * (((y 2 - x2) + β / Real.sqrt x1 * (y 1 - x1)) / xg) := by
          field_simp [hxg'.ne', hsx.ne'] <;> ring
        linarith
      have hy0eq : y 0 = x0 := by
        by_contra hne
        have hlt : Real.log (y 0) - Real.log x0 < y 0 / x0 - 1 := by
          have h := Real.log_lt_sub_one_of_pos (div_pos hy0 hx0') (by
            intro heq'
            apply hne
            exact (div_eq_one_iff_eq hx0'.ne').mp heq')
          rwa [Real.log_div hy0.ne' hx0'.ne'] at h
        have h1' := mul_lt_mul_of_pos_left hlt hα0
        have h2' := mul_le_mul_of_nonneg_left hlogg h1.le
        linarith
      have hygeq : yg = xg := by
        by_contra hne
        have hlt : Real.log yg - Real.log xg < yg / xg - 1 := by
          have h := Real.log_lt_sub_one_of_pos (div_pos hyg hxg') (by
            intro heq'
            apply hne
            exact (div_eq_one_iff_eq hxg'.ne').mp heq')
          rwa [Real.log_div hyg.ne' hxg'.ne'] at h
        have h1' := mul_le_mul_of_nonneg_left hlog0 hα0.le
        have h2' := mul_lt_mul_of_pos_left hlt h1
        linarith
      have hy1eq : y 1 = x1 := by
        by_contra hne
        have hsne : Real.sqrt (y 1) ≠ Real.sqrt x1 := fun h =>
          hne (by nlinarith [Real.sq_sqrt (hy.1 1), Real.sq_sqrt hx1'.le,
            Real.sqrt_nonneg (y 1), Real.sqrt_nonneg x1])
        have hlt : 2 * β * Real.sqrt (y 1) - 2 * β * Real.sqrt x1 <
            β / Real.sqrt x1 * (y 1 - x1) := by
          rw [div_mul_eq_mul_div, lt_div_iff₀ hsx]
          have hsq : (Real.sqrt (y 1) - Real.sqrt x1) ^ 2 > 0 :=
            sq_pos_of_ne_zero (sub_ne_zero.mpr hsne)
          nlinarith [Real.sq_sqrt (hy.1 1), Real.sq_sqrt hx1'.le]
        have h1' := mul_le_mul_of_nonneg_left hlog0 hα0.le
        have h2' := mul_lt_mul_of_pos_left (hlogg.trans_lt (by
          rw [div_sub' hxg'.ne', mul_one, div_lt_div_iff_of_pos_right hxg']
          linarith)) h1
        linarith
      have hy2eq : y 2 = x2 := by
        rw [hygdef, hxgdef, hy1eq] at hygeq
        linarith
      funext l
      fin_cases l
      · exact hy0eq
      · exact hy1eq
      · exact hy2eq
    · -- Zero wealth: both bundles are `0`.
      subst w
      rw [budgetSet_zero_wealth hp, Set.mem_singleton_iff] at hy ⊢
      rw [hy, fn29Demand_zero_wealth hα0 hα1 hβ hp]
  · rintro rfl
    exact ⟨fn29Demand_mem_budgetSet hα0 hα1 hβ hp hw |>.1,
      fun y hy => fn29Utility_le_demand hα0 hα1 hβ hp hw hy⟩

/-- Logarithm of the corner constant `K_c`. -/
theorem fn29_log_Kc {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    Real.log (2 * α ^ α * β ^ (1 - α) * (1 - α) ^ ((1 - α) / 2) / (1 + α) ^ ((1 + α) / 2)) =
      Real.log 2 + α * Real.log α + (1 - α) * Real.log β +
        (1 - α) / 2 * Real.log (1 - α) - (1 + α) / 2 * Real.log (1 + α) := by
  have h1 : 0 < 1 - α := by linarith
  have h2 : 0 < 1 + α := by linarith
  have h2α : (2 : ℝ) * α ^ α ≠ 0 := by positivity
  have h2αβ : (2 : ℝ) * α ^ α * β ^ (1 - α) ≠ 0 := by positivity
  have hnum : (2 : ℝ) * α ^ α * β ^ (1 - α) * (1 - α) ^ ((1 - α) / 2) ≠ 0 := by positivity
  have hden : (1 + α) ^ ((1 + α) / 2) ≠ 0 := by positivity
  rw [Real.log_div hnum hden, Real.log_rpow h2]
  rw [Real.log_mul h2αβ (by positivity), Real.log_rpow h1]
  rw [Real.log_mul h2α (by positivity), Real.log_rpow hβ]
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity), Real.log_rpow hα0]
  ring

/-- Logarithm of the interior constant `C(p₁, p₃)`. -/
theorem fn29_log_const {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {p : Fin 3 → ℝ}
    (hp : StrictlyPositive p) :
    Real.log (fn29Const α p) =
      α * Real.log α - α * Real.log (p 0) +
        (1 - α) * Real.log (1 - α) - (1 - α) * Real.log (p 2) := by
  have h1 : 0 < 1 - α := by linarith
  have h0 := hp 0
  have h2 := hp 2
  rw [fn29Const, Real.log_mul (Real.rpow_pos_of_pos (div_pos hα0 h0) _).ne'
    (Real.rpow_pos_of_pos (div_pos h1 h2) _).ne',
    Real.log_rpow (div_pos hα0 h0), Real.log_rpow (div_pos h1 h2),
    Real.log_div hα0.ne' h0.ne', Real.log_div h1.ne' h2.ne']
  ring

/-- The demanded bundle attains the closed-form indirect utility `fn29Indirect`. -/
theorem fn29Utility_demand_eq_indirect {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) {w : ℝ} (hw : 0 ≤ w) :
    fn29Utility α β (fn29Demand α β p w) = fn29Indirect α β p w := by
  have h1 : 0 < 1 - α := by linarith
  have h2 : 0 < 1 + α := by linarith
  have hp0 := hp 0
  have hp1 := hp 1
  have hp2 := hp 2
  rcases hw.lt_or_eq with hw0 | hw0
  · by_cases hc : w ≤ fn29CritWealth α β p
    · simp only [fn29Demand_corner hc, fn29Indirect, ite_eq_left hc, fn29IndirectCorner,
        fn29_vec3_zero, fn29_vec3_one, fn29_vec3_two, add_zero]
      have hx0 : 0 < 2 * α * w / ((1 + α) * p 0) :=
        div_pos (mul_pos (by positivity) hw0) (mul_pos (by positivity) hp0)
      have hx1 : 0 < (1 - α) * w / ((1 + α) * p 1) :=
        div_pos (mul_pos h1 hw0) (mul_pos (by positivity) hp1)
      have hs : 0 < Real.sqrt ((1 - α) * w / ((1 + α) * p 1)) := Real.sqrt_pos.2 hx1
      have hKc := fn29Kc_pos hα0 hα1 hβ
      have hden : 0 < p 0 ^ α * p 1 ^ ((1 - α) / 2) :=
        mul_pos (Real.rpow_pos_of_pos hp0 _) (Real.rpow_pos_of_pos hp1 _)
      have hLHS : 0 < (2 * α * w / ((1 + α) * p 0)) ^ α *
          (2 * β * Real.sqrt ((1 - α) * w / ((1 + α) * p 1))) ^ (1 - α) :=
        mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.rpow_pos_of_pos (mul_pos (by positivity) hs) _)
      have hRHS : 0 < (2 * α ^ α * β ^ (1 - α) * (1 - α) ^ ((1 - α) / 2) /
          (1 + α) ^ ((1 + α) / 2)) * w ^ ((1 + α) / 2) / (p 0 ^ α * p 1 ^ ((1 - α) / 2)) :=
        div_pos (mul_pos hKc (Real.rpow_pos_of_pos hw0 _)) hden
      apply Real.log_injOn_pos hLHS hRHS
      rw [Real.log_mul (Real.rpow_pos_of_pos hx0 _).ne'
        (Real.rpow_pos_of_pos (mul_pos (by positivity) hs) _).ne',
        Real.log_rpow hx0, Real.log_rpow (mul_pos (by positivity) hs),
        Real.log_mul (by positivity : (2 : ℝ) * β ≠ 0) hs.ne',
        Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hβ.ne',
        Real.log_sqrt hx1.le, Real.log_div hx0.ne' (mul_ne_zero h2.ne' hp0.ne'),
        Real.log_div hx1.ne' (mul_ne_zero h2.ne' hp1.ne'),
        Real.log_mul (by positivity : (2 : ℝ) * α ≠ 0) hw0.ne',
        Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hα0.ne',
        Real.log_mul h1.ne' hw0.ne', Real.log_mul h2.ne' hp0.ne', Real.log_mul h2.ne' hp1.ne',
        Real.log_div hKc.ne' hden.ne', Real.log_mul hKc.ne' (Real.rpow_pos_of_pos hw0 _).ne',
        Real.log_rpow hw0, fn29_log_Kc hα0 hα1 hβ,
        Real.log_mul hp0.ne' (Real.rpow_pos_of_pos hp1 _).ne', Real.log_rpow hp0, Real.log_rpow hp1]
      ring
    · simp only [fn29Demand_interior hα0 hα1 hβ hp (le_of_not_ge hc), fn29Indirect,
        ite_eq_right hc, fn29_vec3_zero, fn29_vec3_one, fn29_vec3_two]
      have hW : 0 < fn29FullIncome β p w := by
        unfold fn29FullIncome
        exact add_pos_of_pos_of_nonneg hw0
          (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hp1.le)
      have hs : Real.sqrt (β ^ 2 * p 2 ^ 2 / p 1 ^ 2) = β * p 2 / p 1 := by
        rw [Real.sqrt_eq_iff_eq_sq (by positivity)
          (div_nonneg (mul_nonneg hβ.le hp2.le) hp1.le)]
        field_simp [hp1.ne'] <;> ring
      rw [hs]
      have hg : (1 - α) * fn29FullIncome β p w / p 2 - 2 * β ^ 2 * p 2 / p 1 +
          2 * β * (β * p 2 / p 1) = (1 - α) * fn29FullIncome β p w / p 2 := by
        field_simp [hp1.ne', hp2.ne'] <;> ring
      rw [hg]
      have hx0 : 0 < α * fn29FullIncome β p w / p 0 := div_pos (mul_pos hα0 hW) hp0
      have hx2 : 0 < (1 - α) * fn29FullIncome β p w / p 2 := div_pos (mul_pos h1 hW) hp2
      have hC := fn29Const_pos hα0 hα1 hp
      apply Real.log_injOn_pos (mul_pos (Real.rpow_pos_of_pos hx0 _)
        (Real.rpow_pos_of_pos hx2 _)) (mul_pos hC hW)
      rw [Real.log_mul (Real.rpow_pos_of_pos hx0 _).ne' (Real.rpow_pos_of_pos hx2 _).ne',
        Real.log_rpow hx0, Real.log_rpow hx2,
        Real.log_mul hC.ne' hW.ne', fn29_log_const hα0 hα1 hp,
        Real.log_div hx0.ne' hp0.ne', Real.log_div hx2.ne' hp2.ne',
        Real.log_mul hα0.ne' hW.ne', Real.log_mul h1.ne' hW.ne']
      ring
  · subst w
    rw [fn29Demand_zero_wealth hα0 hα1 hβ hp]
    have hc : (0 : ℝ) ≤ fn29CritWealth α β p := le_of_lt (fn29CritWealth_pos hα0 hα1 hβ hp)
    simp only [fn29Indirect, ite_eq_left hc, fn29IndirectCorner,
      Real.zero_rpow (by positivity : (1 + α) / 2 ≠ 0), mul_zero, zero_div]
    simp [fn29Utility, Real.zero_rpow hα0.ne']

/-- Global closed form of the indirect utility for `p ≫ 0`, `w ≥ 0`. -/
theorem fn29_indirectUtility_eq {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) {w : ℝ} (hw : 0 ≤ w) :
    indirectUtility (fn29Utility α β) p w = fn29Indirect α β p w := by
  have hx : fn29Demand α β p w ∈ walrasianDemand (fn29Utility α β) p w := by
    rw [fn29_walrasianDemand_eq hα0 hα1 hβ hp hw]
    rfl
  rw [indirectUtility_eq_of_mem hx, fn29Utility_demand_eq_indirect hα0 hα1 hβ hp hw]

/-! ## Global EMP: inversion of indirect utility, uniqueness and expenditure -/

end MWG.ClassicalDemand

