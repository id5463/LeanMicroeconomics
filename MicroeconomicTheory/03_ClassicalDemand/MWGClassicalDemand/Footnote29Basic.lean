/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import MWGClassicalDemand.Footnote29Optimal

/-! Global UMP uniqueness and indirect utility for the Footnote 29 example. -/

namespace MWG.ClassicalDemand

open MWG.ConsumerChoice Kreps.PreferenceProperties Filter Topology Asymptotics

/-- Global uniqueness of the Walrasian demand: `x(p, w) = {fn29Demand p w}` for `p ≫ 0`,
`w ≥ 0`. -/
set_option maxHeartbeats 800000 in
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
        fn29Utility, fn29_vec3_zero, fn29_vec3_one, fn29_vec3_two, add_zero]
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
        ite_eq_right hc, fn29Utility, fn29_vec3_zero, fn29_vec3_one, fn29_vec3_two]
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

