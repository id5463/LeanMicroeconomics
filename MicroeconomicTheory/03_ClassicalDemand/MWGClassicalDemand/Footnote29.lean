/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import MWGClassicalDemand.Footnote29Dual

/-! Equal-revenue tax misranking for MWG Footnote 29. -/

namespace MWG.ClassicalDemand

open MWG.ConsumerChoice Kreps.PreferenceProperties Filter Topology Asymptotics


/-- Exponent `α = 1/10`. -/
noncomputable def fn29α : ℝ := 1 / 10

/-- Parameter `β = 1`. -/
noncomputable def fn29β : ℝ := 1

/-- Base prices `p⁰ = (1, 1, 1)`. -/
noncomputable def fn29p0 : Fin 3 → ℝ := ![1, 1, 1]

/-- Initial wealth `w = 15/4` (full income `W = w + 1 = 19/4`). -/
noncomputable def fn29w : ℝ := 15 / 4

/-- Price path for tax 1 on good 1: `p¹(t) = (1 + t, 1, 1)`. -/
noncomputable def fn29p1 (t : ℝ) : Fin 3 → ℝ := priceLine fn29p0 0 (1 + t)

/-- Price path for tax 2 on good 2: `p²(s) = (1, 1 + s, 1)`. -/
noncomputable def fn29p2 (s : ℝ) : Fin 3 → ℝ := priceLine fn29p0 1 (1 + s)

/-- Equal-revenue tax rate on good 1 for revenue `T`. -/
noncomputable def fn29τ1 (T : ℝ) : ℝ := 40 * T / (19 - 40 * T)

/-- Equal-revenue tax rate on good 2 (small-tax branch) for revenue `T`. -/
noncomputable def fn29τ2 (T : ℝ) : ℝ := 2 * T / (1 - 2 * T + Real.sqrt (1 - 4 * T))

theorem fn29α_pos : 0 < fn29α := by norm_num [fn29α]
theorem fn29α_lt : fn29α < 1 := by norm_num [fn29α]
theorem fn29β_pos : 0 < fn29β := by norm_num [fn29β]
theorem fn29w_pos : 0 < fn29w := by norm_num [fn29w]

theorem fn29p0_pos : StrictlyPositive fn29p0 := by
  intro l
  fin_cases l <;> norm_num [fn29p0]

theorem fn29p1_pos {t : ℝ} (ht : 0 ≤ t) : StrictlyPositive (fn29p1 t) := by
  intro l
  fin_cases l <;> simp [fn29p1, fn29p0, priceLine] <;> linarith

theorem fn29p2_pos {s : ℝ} (hs : 0 ≤ s) : StrictlyPositive (fn29p2 s) := by
  intro l
  fin_cases l <;> simp [fn29p2, fn29p0, priceLine] <;> linarith

theorem fn29_fullIncome_p0 : fn29FullIncome fn29β fn29p0 fn29w = 19 / 4 := by
  norm_num [fn29FullIncome, fn29β, fn29p0, fn29w]

theorem fn29_critWealth_p0 : fn29CritWealth fn29α fn29β fn29p0 = 11 / 9 := by
  norm_num [fn29CritWealth, fn29α, fn29β, fn29p0]

theorem fn29_w_gt_crit : fn29CritWealth fn29α fn29β fn29p0 < fn29w := by
  rw [fn29_critWealth_p0, fn29w]
  norm_num

/-- For `0 < T ≤ 1/8`, the tax rate on good 1 is positive. -/
theorem fn29τ1_pos {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) : 0 < fn29τ1 T := by
  unfold fn29τ1
  apply div_pos (by linarith)
  linarith

/-- For `0 < T ≤ 1/8`, the tax rate on good 2 is positive. -/
theorem fn29τ2_pos {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) : 0 < fn29τ2 T := by
  unfold fn29τ2
  have hs : 0 ≤ Real.sqrt (1 - 4 * T) := Real.sqrt_nonneg _
  apply div_pos (by linarith)
  linarith

/-- For `0 < T ≤ 1/8`, the tax rate on good 2 is at most `1/3`. -/
theorem fn29τ2_le {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) : fn29τ2 T ≤ 1 / 3 := by
  unfold fn29τ2
  have hs : 0 ≤ Real.sqrt (1 - 4 * T) := Real.sqrt_nonneg _
  rw [div_le_iff₀ (by linarith : 0 < 1 - 2 * T + Real.sqrt (1 - 4 * T))]
  linarith

/-- Rationalized form of `fn29τ2`. -/
theorem fn29τ2_rationalized {T : ℝ} (hT : T ≠ 0) :
    fn29τ2 T = (1 - 2 * T - Real.sqrt (1 - 4 * T)) / (2 * T) := by
  unfold fn29τ2
  have hs : Real.sqrt (1 - 4 * T) ^ 2 = 1 - 4 * T := Real.sq_sqrt (by
    by_contra h
    push Not at h
    have : T = 0 := by linarith
    exact hT this)
  have hden : 1 - 2 * T + Real.sqrt (1 - 4 * T) ≠ 0 := by
    intro h
    have h' : Real.sqrt (1 - 4 * T) = 2 * T - 1 := by linarith
    nlinarith [Real.sqrt_nonneg (1 - 4 * T)]
  field_simp
  nlinarith

/-- Interior-regime check along tax 1's price path. -/
theorem fn29_crit_p1 {t : ℝ} (ht : 0 ≤ t) :
    fn29CritWealth fn29α fn29β (fn29p1 t) = 11 / 9 := by
  norm_num [fn29CritWealth, fn29α, fn29β, fn29p1, fn29p0, priceLine]

/-- Interior-regime check along tax 2's price path for `0 < T ≤ 1/8`. -/
theorem fn29_crit_p2 {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    fn29CritWealth fn29α fn29β (fn29p2 (fn29τ2 T)) < fn29w := by
  have hτ := fn29τ2_le hT hT'
  have hτ0 := fn29τ2_pos hT hT'
  have hsq : (1 + fn29τ2 T) ^ 2 ≤ 16 / 9 := by nlinarith
  norm_num [fn29CritWealth, fn29α, fn29β, fn29p2, fn29p0, priceLine, fn29w]
  nlinarith

/-- The demand along tax 1's price path. -/
theorem fn29_demand1 {t : ℝ} (ht : 0 ≤ t) :
    fn29Demand fn29α fn29β (fn29p1 t) fn29w =
      ![19 / (40 * (1 + t)), 1, 127 / 40 - 2 * t / (1 + t) * 0 - 2 * (t / (1 + t))] := by
  have hc : ¬ fn29CritWealth fn29α fn29β (fn29p1 t) ≤ fn29w := by
    rw [fn29_crit_p1 ht, fn29w]
    norm_num
  rw [fn29Demand_interior fn29α_pos fn29α_lt fn29β_pos (fn29p1_pos ht) (le_of_not_ge hc)]
  have hW : fn29FullIncome fn29β (fn29p1 t) fn29w = 19 / 4 := by
    norm_num [fn29FullIncome, fn29β, fn29p1, fn29p0, priceLine, fn29w]
  rw [hW]
  funext l
  fin_cases l <;> simp [fn29α, fn29β, fn29p1, fn29p0, priceLine] <;> ring

/-- Demand on good 1 along tax 1's price path. -/
theorem fn29_demand1_zero {t : ℝ} (ht : 0 ≤ t) :
    fn29Demand fn29α fn29β (fn29p1 t) fn29w 0 = 19 / (40 * (1 + t)) := by
  rw [fn29_demand1 ht]
  simp

/-- Demand on good 2 along tax 2's price path. -/
theorem fn29_demand2_one {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    fn29Demand fn29α fn29β (fn29p2 (fn29τ2 T)) fn29w 1 = 1 / (1 + fn29τ2 T) ^ 2 := by
  have hc := fn29_crit_p2 hT hT'
  rw [fn29Demand_interior fn29α_pos fn29α_lt fn29β_pos
    (fn29p2_pos (fn29τ2_pos hT hT').le) hc.le]
  simp [fn29β, fn29p2, fn29p0, priceLine]

/-- Equal-revenue identity for tax 1: `τ₁(T) x₁(p¹(τ₁(T)), w) = T`. -/
theorem fn29_revenue1 {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    fn29τ1 T * fn29Demand fn29α fn29β (fn29p1 (fn29τ1 T)) fn29w 0 = T := by
  have hτ := fn29τ1_pos hT hT'
  rw [fn29_demand1_zero hτ.le]
  unfold fn29τ1
  field_simp
  ring

/-- Equal-revenue identity for tax 2: `τ₂(T) x₂(p²(τ₂(T)), w) = T`. -/
theorem fn29_revenue2 {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    fn29τ2 T * fn29Demand fn29α fn29β (fn29p2 (fn29τ2 T)) fn29w 1 = T := by
  have hτ := fn29τ2_pos hT hT'
  rw [fn29_demand2_one hT hT']
  unfold fn29τ2
  have hs : Real.sqrt (1 - 4 * T) ^ 2 = 1 - 4 * T := Real.sq_sqrt (by linarith)
  have hden : 0 < 1 - 2 * T + Real.sqrt (1 - 4 * T) := by
    have := Real.sqrt_nonneg (1 - 4 * T)
    linarith
  have hkey : (1 + 2 * T / (1 - 2 * T + Real.sqrt (1 - 4 * T))) ^ 2 =
      2 / (1 - 2 * T + Real.sqrt (1 - 4 * T)) := by
    have hnum : (1 - 2 * T + Real.sqrt (1 - 4 * T) + 2 * T) ^ 2 =
        2 * (1 - 2 * T + Real.sqrt (1 - 4 * T)) ^ 2 := by
      nlinarith [hs]
    field_simp
    nlinarith
  rw [hkey]
  field_simp

/-! ## Closed forms of the three deadweight losses in the tax rate -/

/-- `DWL₁^{EV}(t) = -t x₁(p¹, w) - EV(p⁰, p¹, w)`. -/
noncomputable def fn29DwlEV1 (t : ℝ) : ℝ :=
  19 / 4 * (1 - t / (10 * (1 + t)) - (1 + t) ^ (-(1 / 10 : ℝ)))

/-- `DWL₁^{CV}(t) = -CV(p⁰, p¹, w) - t h₁(p¹, u⁰)`. -/
noncomputable def fn29DwlCV1 (t : ℝ) : ℝ :=
  19 / 4 * ((1 + t) ^ (1 / 10 : ℝ) - 1) - 19 * t / 40 * (1 + t) ^ (-(9 / 10 : ℝ))

/-- `DWL₁^{AV}(t) = -AV(p⁰, p¹, w) - t x₁(p¹, w)`. -/
noncomputable def fn29DwlAV1 (t : ℝ) : ℝ :=
  19 / 40 * Real.log (1 + t) - 19 * t / (40 * (1 + t))

/-- `DWL₂^{EV}(s) = -s x₂(p², w) - EV(p⁰, p², w)`. -/
noncomputable def fn29DwlEV2 (s : ℝ) : ℝ := s / (1 + s)

/-- `DWL₂^{CV}(s) = -CV(p⁰, p², w) - s h₂(p², u⁰)`. -/
noncomputable def fn29DwlCV2 (s : ℝ) : ℝ := (s / (1 + s)) ^ 2

/-- `DWL₂^{AV}(s) = -AV(p⁰, p², w) - s x₂(p², w)`. -/
noncomputable def fn29DwlAV2 (s : ℝ) : ℝ := (s / (1 + s)) ^ 2

/-- Self-expenditure at `p⁰` is `w` (equation (3.E.1)). -/
theorem fn29_exp_self_p0 :
    expenditure (fn29Utility fn29α fn29β) fn29p0
      (indirectUtility (fn29Utility fn29α fn29β) fn29p0 fn29w) = fn29w :=
  equation_3_E_1_left (representsOn_utilityPref _ _)
    (fn29Utility_continuousOn fn29α_pos.le fn29α_lt.le)
    (fn29Utility_lns fn29α_pos fn29α_lt fn29β_pos) fn29p0_pos fn29w_pos.le

/-- Indirect utility along tax 1's price path. -/
theorem fn29_indirect_p1 {t : ℝ} (ht : 0 ≤ t) :
    fn29Indirect fn29α fn29β (fn29p1 t) fn29w =
      fn29Const fn29α fn29p0 * (19 / 4) * (1 + t) ^ (-(1 / 10 : ℝ)) := by
  have hc : ¬ fn29CritWealth fn29α fn29β (fn29p1 t) ≤ fn29w := by
    rw [fn29_crit_p1 ht, fn29w]
    norm_num
  rw [fn29Indirect, if_neg hc]
  have hW : fn29FullIncome fn29β (fn29p1 t) fn29w = 19 / 4 := by
    norm_num [fn29FullIncome, fn29β, fn29p1, fn29p0, priceLine, fn29w]
  rw [hW, fn29Const, fn29Const]
  norm_num [fn29α, fn29β, fn29p1, fn29p0, priceLine]
  rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1 / 10) (by linarith : 0 ≤ 1 + t),
    Real.rpow_neg (by linarith : 0 < 1 + t)]
  ring

/-- Indirect utility along tax 2's price path. -/
theorem fn29_indirect_p2 {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    fn29Indirect fn29α fn29β (fn29p2 (fn29τ2 T)) fn29w =
      fn29Const fn29α fn29p0 * (fn29w + 1 / (1 + fn29τ2 T) ^ 2) := by
  have hc := fn29_crit_p2 hT hT'
  rw [fn29Indirect, if_neg (not_le.mpr hc)]
  have hC : fn29Const fn29α (fn29p2 (fn29τ2 T)) = fn29Const fn29α fn29p0 := by
    norm_num [fn29Const, fn29α, fn29β, fn29p2, fn29p0, priceLine]
  rw [hC]
  norm_num [fn29FullIncome, fn29β, fn29p2, fn29p0, priceLine]

/-- Expenditure at `p⁰` for utility levels attained along tax 1's path. -/
theorem fn29_exp_p0_of_p1 {t : ℝ} (ht : 0 ≤ t) :
    expenditure (fn29Utility fn29α fn29β) fn29p0
      (indirectUtility (fn29Utility fn29α fn29β) (fn29p1 t) fn29w) =
      19 / 4 * (1 + t) ^ (-(1 / 10 : ℝ)) - 1 := by
  rw [fn29_indirectUtility_eq fn29α_pos fn29α_lt fn29β_pos (fn29p1_pos ht) fn29w_pos.le,
    fn29_indirect_p1 ht, fn29_expenditure_eq fn29α_pos fn29α_lt fn29β_pos fn29p0_pos]
  have hC : fn29Const fn29α fn29p0 ≠ 0 := (fn29Const_pos fn29α_pos fn29α_lt fn29p0_pos).ne'
  have hC0 := fn29Const_pos fn29α_pos fn29α_lt fn29p0_pos
  have hpos : (0 : ℝ) < fn29Const fn29α fn29p0 * (19 / 4) * (1 + t) ^ (-(1 / 10 : ℝ)) := by
    have := Real.rpow_pos_of_pos (show (0 : ℝ) < 1 + t by linarith) (-(1 / 10 : ℝ))
    positivity
  have hcrit : fn29CritUtil fn29α fn29β fn29p0 <
      fn29Const fn29α fn29p0 * (19 / 4) * (1 + t) ^ (-(1 / 10 : ℝ)) := by
    have hpow : (1 + t) ^ (-(1 / 10 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg (by linarith : 0 < 1 + t)]
      have : 1 ≤ (1 + t) ^ (1 / 10 : ℝ) := by
        simpa using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 1 ≤ 1 + t)
          (by norm_num : (0 : ℝ) ≤ 1 / 10)
      exact inv_le_one_of_one_le₀ this
    have hbase : fn29CritUtil fn29α fn29β fn29p0 < fn29Const fn29α fn29p0 * (19 / 4) := by
      norm_num [fn29CritUtil, fn29Const, fn29α, fn29β, fn29p0]
      have : (0 : ℝ) < fn29Const fn29α fn29p0 * (19 / 4) := by positivity
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hpow (show 0 ≤ fn29Const fn29α fn29p0 * (19 / 4) by
      positivity)
    nlinarith
  rw [fn29Exp, if_neg (not_le.mpr hpos), if_neg (not_le.mpr hcrit)]
  field_simp

/-- Expenditure at `p⁰` for utility levels attained along tax 2's path. -/
theorem fn29_exp_p0_of_p2 {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    expenditure (fn29Utility fn29α fn29β) fn29p0
      (indirectUtility (fn29Utility fn29α fn29β) (fn29p2 (fn29τ2 T)) fn29w) =
      fn29w - 1 + 1 / (1 + fn29τ2 T) ^ 2 := by
  rw [fn29_indirectUtility_eq fn29α_pos fn29α_lt fn29β_pos
    (fn29p2_pos (fn29τ2_pos hT hT').le) fn29w_pos.le, fn29_indirect_p2 hT hT',
    fn29_expenditure_eq fn29α_pos fn29α_lt fn29β_pos fn29p0_pos]
  have hC : fn29Const fn29α fn29p0 ≠ 0 := (fn29Const_pos fn29α_pos fn29α_lt fn29p0_pos).ne'
  have hC0 := fn29Const_pos fn29α_pos fn29α_lt fn29p0_pos
  have hpos : (0 : ℝ) < fn29Const fn29α fn29p0 * (fn29w + 1 / (1 + fn29τ2 T) ^ 2) := by
    positivity
  have hcrit : fn29CritUtil fn29α fn29β fn29p0 <
      fn29Const fn29α fn29p0 * (fn29w + 1 / (1 + fn29τ2 T) ^ 2) := by
    have hbase : fn29CritUtil fn29α fn29β fn29p0 < fn29Const fn29α fn29p0 * fn29w := by
      norm_num [fn29CritUtil, fn29Const, fn29α, fn29β, fn29p0, fn29w]
      have : (0 : ℝ) < fn29Const fn29α fn29p0 * fn29w := by positivity
      nlinarith
    have : 0 < fn29Const fn29α fn29p0 * (1 / (1 + fn29τ2 T) ^ 2) := by positivity
    nlinarith
  rw [fn29Exp, if_neg (not_le.mpr hpos), if_neg (not_le.mpr hcrit)]
  field_simp
  ring

/-- Equation (3.I.5) for tax 1: `-t x₁(p¹, w) - EV(p⁰, p¹, w) = fn29DwlEV1 t`. -/
theorem fn29_dwl_ev1_eq {t : ℝ} (ht : 0 ≤ t) :
    -(t * fn29Demand fn29α fn29β (fn29p1 t) fn29w 0) -
      equivalentVariation (fn29Utility fn29α fn29β) fn29p0 (fn29p1 t) fn29w =
      fn29DwlEV1 t := by
  rw [equivalentVariation, fn29_exp_p0_of_p1 ht, fn29_exp_self_p0, fn29_demand1_zero ht,
    fn29DwlEV1, fn29w]
  ring

/-- Expenditure at `p¹(t)` for `u⁰ = v(p⁰, w)`. -/
theorem fn29_exp_p1_u0 {t : ℝ} (ht : 0 ≤ t) :
    expenditure (fn29Utility fn29α fn29β) (fn29p1 t)
      (indirectUtility (fn29Utility fn29α fn29β) fn29p0 fn29w) =
      19 / 4 * (1 + t) ^ (1 / 10 : ℝ) - 1 := by
  rw [fn29_indirectUtility_eq fn29α_pos fn29α_lt fn29β_pos fn29p0_pos fn29w_pos.le,
    fn29_expenditure_eq fn29α_pos fn29α_lt fn29β_pos (fn29p1_pos ht)]
  have hC0 := fn29Const_pos fn29α_pos fn29α_lt fn29p0_pos
  have hCt : fn29Const fn29α (fn29p1 t) =
      fn29Const fn29α fn29p0 * (1 + t) ^ (-(1 / 10 : ℝ)) := by
    norm_num [fn29Const, fn29α, fn29β, fn29p1, fn29p0, priceLine]
    rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1 / 10) (by linarith : 0 ≤ 1 + t),
      Real.rpow_neg (by linarith : 0 < 1 + t)]
    ring
  have hCt0 : 0 < fn29Const fn29α (fn29p1 t) := fn29Const_pos fn29α_pos fn29α_lt (fn29p1_pos ht)
  have hpow_pos : (0 : ℝ) < (1 + t) ^ (-(1 / 10 : ℝ)) :=
    Real.rpow_pos_of_pos (by linarith) _
  have hpow_le : (1 + t) ^ (-(1 / 10 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg (by linarith : 0 < 1 + t)]
    have : 1 ≤ (1 + t) ^ (1 / 10 : ℝ) := by
      simpa using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 1 ≤ 1 + t)
        (by norm_num : (0 : ℝ) ≤ 1 / 10)
    exact inv_le_one_of_one_le₀ this
  have hpos : (0 : ℝ) < fn29Const fn29α fn29p0 * (19 / 4) := by positivity
  have hcrit : fn29CritUtil fn29α fn29β (fn29p1 t) < fn29Const fn29α fn29p0 * (19 / 4) := by
    have hbase : fn29CritUtil fn29α fn29β (fn29p1 t) =
        20 / 9 * fn29Const fn29α (fn29p1 t) := by
      norm_num [fn29CritUtil, fn29α, fn29β, fn29p1, fn29p0, priceLine]
    rw [hbase, hCt]
    have hmul := mul_le_mul_of_nonneg_left hpow_le (show 0 ≤ 20 / 9 * fn29Const fn29α fn29p0 by
      positivity)
    nlinarith
  rw [fn29Exp, if_neg (not_le.mpr hpos), if_neg (not_le.mpr hcrit), hCt]
  have hCne : fn29Const fn29α fn29p0 ≠ 0 := hC0.ne'
  have hpow_ne : (1 + t) ^ (-(1 / 10 : ℝ)) ≠ 0 := hpow_pos.ne'
  have hinv : ((1 + t) ^ (-(1 / 10 : ℝ)))⁻¹ = (1 + t) ^ (1 / 10 : ℝ) := by
    rw [Real.rpow_neg (by linarith : 0 < 1 + t), inv_inv]
  field_simp
  rw [← hinv]

/-- Hicksian demand on good 1 at `p¹(t)`, `u⁰`. -/
theorem fn29_hicks1_zero {t : ℝ} (ht : 0 ≤ t) :
    fn29Hicks fn29α fn29β (fn29p1 t)
      (indirectUtility (fn29Utility fn29α fn29β) fn29p0 fn29w) 0 =
      19 / 40 * (1 + t) ^ (-(9 / 10 : ℝ)) := by
  have hW := (fn29Indirect_exp fn29α_pos fn29α_lt fn29β_pos (fn29p1_pos ht)
    (show 0 < indirectUtility (fn29Utility fn29α fn29β) fn29p0 fn29w by
      rw [fn29_indirectUtility_eq fn29α_pos fn29α_lt fn29β_pos fn29p0_pos fn29w_pos.le]
      have hC := fn29Const_pos fn29α_pos fn29α_lt fn29p0_pos
      rw [← fn29_fullIncome_p0, ← fn29Indirect, ← fn29_indirectUtility_eq fn29α_pos fn29α_lt
        fn29β_pos fn29p0_pos fn29w_pos.le]
      exact relations_indirectUtility_gt_zero (representsOn_utilityPref _ _)
        (fn29Utility_continuousOn fn29α_pos.le fn29α_lt.le)
        (fn29Utility_lns fn29α_pos fn29α_lt fn29β_pos) fn29p0_pos fn29w_pos)).1
  unfold fn29Hicks
  rw [fn29Demand_interior fn29α_pos fn29α_lt fn29β_pos (fn29p1_pos ht) (by
    rw [fn29_crit_p1 ht]
    have := fn29_exp_p1_u0 ht
    rw [fn29_expenditure_eq fn29α_pos fn29α_lt fn29β_pos (fn29p1_pos ht)] at this
    have h1 : (1 + t) ^ (1 / 10 : ℝ) ≥ 1 := by
      simpa using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 1 ≤ 1 + t)
        (by norm_num : (0 : ℝ) ≤ 1 / 10)
    have hW' : fn29Exp fn29α fn29β (fn29p1 t)
        (indirectUtility (fn29Utility fn29α fn29β) fn29p0 fn29w) =
        19 / 4 * (1 + t) ^ (1 / 10 : ℝ) - 1 := by
      rw [← fn29_expenditure_eq fn29α_pos fn29α_lt fn29β_pos (fn29p1_pos ht)]
      exact this
    rw [hW']
    nlinarith)]
  simp only [Matrix.cons_val_zero]
  have hW' : fn29Exp fn29α fn29β (fn29p1 t)
      (indirectUtility (fn29Utility fn29α fn29β) fn29p0 fn29w) =
      19 / 4 * (1 + t) ^ (1 / 10 : ℝ) - 1 := by
    rw [← fn29_expenditure_eq fn29α_pos fn29α_lt fn29β_pos (fn29p1_pos ht)]
    exact fn29_exp_p1_u0 ht
  rw [hW']
  have hfull : fn29FullIncome fn29β (fn29p1 t)
      (19 / 4 * (1 + t) ^ (1 / 10 : ℝ) - 1) = 19 / 4 * (1 + t) ^ (1 / 10 : ℝ) := by
    norm_num [fn29FullIncome, fn29β, fn29p1, fn29p0, priceLine]
    ring
  rw [hfull]
  norm_num [fn29α, fn29β, fn29p1, fn29p0, priceLine]
  have hpow : (1 + t) ^ (1 / 10 : ℝ) / (1 + t) = (1 + t) ^ (-(9 / 10 : ℝ)) := by
    rw [Real.rpow_neg (by linarith : 0 < 1 + t)]
    have h := Real.rpow_add (show (0 : ℝ) < 1 + t by linarith) (1 / 10 : ℝ) (-(1 / 10 : ℝ))
    norm_num at h
    field_simp at h ⊢
    nlinarith [h]
  rw [div_mul_eq_mul_div, hpow]

/-- Equation (3.I.6) for tax 1: `-CV(p⁰, p¹, w) - t h₁(p¹, u⁰) = fn29DwlCV1 t`. -/
theorem fn29_dwl_cv1_eq {t : ℝ} (ht : 0 ≤ t) :
    -compensatingVariation (fn29Utility fn29α fn29β) fn29p0 (fn29p1 t) fn29w -
      t * hicksianOf (fn29Utility fn29α fn29β) (fn29Demand fn29α fn29β) (fn29p1 t)
        (indirectUtility (fn29Utility fn29α fn29β) fn29p0 fn29w) 0 =
      fn29DwlCV1 t := by
  have hself : expenditure (fn29Utility fn29α fn29β) (fn29p1 t)
      (indirectUtility (fn29Utility fn29α fn29β) (fn29p1 t) fn29w) = fn29w :=
    equation_3_E_1_left (representsOn_utilityPref _ _)
      (fn29Utility_continuousOn fn29α_pos.le fn29α_lt.le)
      (fn29Utility_lns fn29α_pos fn29α_lt fn29β_pos) (fn29p1_pos ht) fn29w_pos.le
  rw [compensatingVariation, hself, fn29_exp_p1_u0 ht,
    fn29_hicksianOf_eq fn29α_pos fn29α_lt fn29β_pos (fn29p1_pos ht),
    fn29_hicks1_zero ht, fn29DwlCV1, fn29w]
  ring

/-- Area variation along tax 1's price path: `AV = -19/40 log(1 + t)`. -/
theorem fn29_av1_eq {t : ℝ} (ht : 0 ≤ t) :
    areaVariation (fn29Demand fn29α fn29β) fn29p0 0 1 (1 + t) fn29w =
      -19 / 40 * Real.log (1 + t) := by
  unfold areaVariation
  have hcongr : ∀ s ∈ Set.uIcc (1 + t) 1,
      fn29Demand fn29α fn29β (priceLine fn29p0 0 s) fn29w 0 = 19 / 40 * s⁻¹ := by
    intro s hs
    have hs0 : 0 < s := by
      rcases le_total (1 + t) 1 with h | h
      · rw [Set.uIcc_of_le h] at hs
        linarith [hs.1]
      · rw [Set.uIcc_of_ge h] at hs
        linarith [hs.2]
    have hc : ¬ fn29CritWealth fn29α fn29β (priceLine fn29p0 0 s) ≤ fn29w := by
      have : fn29CritWealth fn29α fn29β (priceLine fn29p0 0 s) = 11 / 9 := by
        norm_num [fn29CritWealth, fn29α, fn29β, fn29p0, priceLine]
      rw [this, fn29w]
      norm_num
    rw [fn29Demand_interior fn29α_pos fn29α_lt fn29β_pos (priceLine_pos fn29p0_pos 0 hs0)
      (le_of_not_ge hc)]
    have hW : fn29FullIncome fn29β (priceLine fn29p0 0 s) fn29w = 19 / 4 := by
      norm_num [fn29FullIncome, fn29β, fn29p0, priceLine, fn29w]
    rw [hW]
    simp [fn29α, fn29p0, priceLine]
    ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  have hinv := integral_inv_of_pos (show (0 : ℝ) < 1 + t by linarith) (by norm_num : (0 : ℝ) < 1)
  rw [hinv, Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by linarith : (1 + t) ≠ 0), Real.log_one]
  ring

/-- AV-based deadweight loss for tax 1. -/
theorem fn29_dwl_av1_eq {t : ℝ} (ht : 0 ≤ t) :
    -areaVariation (fn29Demand fn29α fn29β) fn29p0 0 1 (1 + t) fn29w -
      t * fn29Demand fn29α fn29β (fn29p1 t) fn29w 0 = fn29DwlAV1 t := by
  rw [fn29_av1_eq ht, fn29_demand1_zero ht, fn29DwlAV1]
  ring

/-- Equation (3.I.5) for tax 2: `-s x₂(p², w) - EV(p⁰, p², w) = fn29DwlEV2 s`. -/
theorem fn29_dwl_ev2_eq {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    -(fn29τ2 T * fn29Demand fn29α fn29β (fn29p2 (fn29τ2 T)) fn29w 1) -
      equivalentVariation (fn29Utility fn29α fn29β) fn29p0 (fn29p2 (fn29τ2 T)) fn29w =
      fn29DwlEV2 (fn29τ2 T) := by
  have hτ := fn29τ2_pos hT hT'
  have hτ1 : 1 + fn29τ2 T ≠ 0 := by linarith
  rw [equivalentVariation, fn29_exp_p0_of_p2 hT hT', fn29_exp_self_p0, fn29_demand2_one hT hT',
    fn29DwlEV2]
  field_simp
  ring

/-- Expenditure at `p²(s)` for `u⁰ = v(p⁰, w)`. -/
theorem fn29_exp_p2_u0 {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    expenditure (fn29Utility fn29α fn29β) (fn29p2 (fn29τ2 T))
      (indirectUtility (fn29Utility fn29α fn29β) fn29p0 fn29w) =
      19 / 4 - 1 / (1 + fn29τ2 T) := by
  rw [fn29_indirectUtility_eq fn29α_pos fn29α_lt fn29β_pos fn29p0_pos fn29w_pos.le,
    fn29_expenditure_eq fn29α_pos fn29α_lt fn29β_pos (fn29p2_pos (fn29τ2_pos hT hT').le)]
  have hC : fn29Const fn29α (fn29p2 (fn29τ2 T)) = fn29Const fn29α fn29p0 := by
    norm_num [fn29Const, fn29α, fn29β, fn29p2, fn29p0, priceLine]
  have hC0 := fn29Const_pos fn29α_pos fn29α_lt fn29p0_pos
  have hτ := fn29τ2_pos hT hT'
  have hτle := fn29τ2_le hT hT'
  have hpos : (0 : ℝ) < fn29Const fn29α fn29p0 * (19 / 4) := by positivity
  have hcrit : fn29CritUtil fn29α fn29β (fn29p2 (fn29τ2 T)) <
      fn29Const fn29α fn29p0 * (19 / 4) := by
    have hbase : fn29CritUtil fn29α fn29β (fn29p2 (fn29τ2 T)) =
        20 / 9 * (1 + fn29τ2 T) ^ 2 * fn29Const fn29α fn29p0 := by
      norm_num [fn29CritUtil, fn29α, fn29β, fn29p2, fn29p0, priceLine, hC]
      ring
    rw [hbase, hC]
    have hsq : (1 + fn29τ2 T) ^ 2 ≤ 16 / 9 := by nlinarith
    nlinarith
  rw [fn29Exp, if_neg (not_le.mpr hpos), if_neg (not_le.mpr hcrit), hC]
  have hCne : fn29Const fn29α fn29p0 ≠ 0 := hC0.ne'
  field_simp
  ring

/-- Hicksian demand on good 2 at `p²(s)`, `u⁰`. -/
theorem fn29_hicks2_one {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    fn29Hicks fn29α fn29β (fn29p2 (fn29τ2 T))
      (indirectUtility (fn29Utility fn29α fn29β) fn29p0 fn29w) 1 =
      1 / (1 + fn29τ2 T) ^ 2 := by
  have hτ := fn29τ2_pos hT hT'
  have hτle := fn29τ2_le hT hT'
  have hW' : fn29Exp fn29α fn29β (fn29p2 (fn29τ2 T))
      (indirectUtility (fn29Utility fn29α fn29β) fn29p0 fn29w) =
      19 / 4 - 1 / (1 + fn29τ2 T) := by
    rw [← fn29_expenditure_eq fn29α_pos fn29α_lt fn29β_pos (fn29p2_pos hτ.le)]
    exact fn29_exp_p2_u0 hT hT'
  unfold fn29Hicks
  rw [fn29Demand_interior fn29α_pos fn29α_lt fn29β_pos (fn29p2_pos hτ.le) (by
    rw [hW', fn29CritWealth]
    norm_num [fn29α, fn29β, fn29p2, fn29p0, priceLine]
    have hsq : (1 + fn29τ2 T) ^ 2 ≤ 16 / 9 := by nlinarith
    have hpos : 0 < 1 + fn29τ2 T := by linarith
    rw [div_le_iff₀ (by positivity : 0 < (1 + fn29τ2 T) ^ 2)]
    nlinarith)]
  simp [fn29β, fn29p2, fn29p0, priceLine]

/-- Equation (3.I.6) for tax 2: `-CV(p⁰, p², w) - s h₂(p², u⁰) = fn29DwlCV2 s`. -/
theorem fn29_dwl_cv2_eq {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    -compensatingVariation (fn29Utility fn29α fn29β) fn29p0 (fn29p2 (fn29τ2 T)) fn29w -
      fn29τ2 T * hicksianOf (fn29Utility fn29α fn29β) (fn29Demand fn29α fn29β)
        (fn29p2 (fn29τ2 T)) (indirectUtility (fn29Utility fn29α fn29β) fn29p0 fn29w) 1 =
      fn29DwlCV2 (fn29τ2 T) := by
  have hτ := fn29τ2_pos hT hT'
  have hτ1 : 1 + fn29τ2 T ≠ 0 := by linarith
  have hself : expenditure (fn29Utility fn29α fn29β) (fn29p2 (fn29τ2 T))
      (indirectUtility (fn29Utility fn29α fn29β) (fn29p2 (fn29τ2 T)) fn29w) = fn29w :=
    equation_3_E_1_left (representsOn_utilityPref _ _)
      (fn29Utility_continuousOn fn29α_pos.le fn29α_lt.le)
      (fn29Utility_lns fn29α_pos fn29α_lt fn29β_pos) (fn29p2_pos hτ.le) fn29w_pos.le
  rw [compensatingVariation, hself, fn29_exp_p2_u0 hT hT',
    fn29_hicksianOf_eq fn29α_pos fn29α_lt fn29β_pos (fn29p2_pos hτ.le),
    fn29_hicks2_one hT hT', fn29DwlCV2, fn29w]
  field_simp
  ring

/-- Area variation along tax 2's price path: `AV = s / (1 + s)`. -/
theorem fn29_av2_eq {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    areaVariation (fn29Demand fn29α fn29β) fn29p0 1 1 (1 + fn29τ2 T) fn29w =
      fn29τ2 T / (1 + fn29τ2 T) := by
  have hτ := fn29τ2_pos hT hT'
  have hτ1 : 1 + fn29τ2 T ≠ 0 := by linarith
  unfold areaVariation
  have hcongr : ∀ s ∈ Set.uIcc (1 + fn29τ2 T) 1,
      fn29Demand fn29α fn29β (priceLine fn29p0 1 s) fn29w 1 = s ^ (-2 : ℤ) := by
    intro s hs
    have hs0 : 0 < s := by
      rcases le_total (1 + fn29τ2 T) 1 with h | h
      · rw [Set.uIcc_of_le h] at hs
        linarith [hs.1]
      · rw [Set.uIcc_of_ge h] at hs
        linarith [hs.2]
    have hc : ¬ fn29CritWealth fn29α fn29β (priceLine fn29p0 1 s) ≤ fn29w := by
      have hsle : s ≤ 1 + fn29τ2 T := by
        rcases le_total (1 + fn29τ2 T) 1 with h | h
        · rw [Set.uIcc_of_le h] at hs
          linarith [hs.2]
        · rw [Set.uIcc_of_ge h] at hs
          linarith [hs.1]
      have hsq : s ^ 2 ≤ (1 + fn29τ2 T) ^ 2 := by nlinarith [hs0]
      have hτle := fn29τ2_le hT hT'
      norm_num [fn29CritWealth, fn29α, fn29β, fn29p0, priceLine, fn29w]
      nlinarith
    rw [fn29Demand_interior fn29α_pos fn29α_lt fn29β_pos (priceLine_pos fn29p0_pos 1 hs0)
      (le_of_not_ge hc)]
    simp [fn29β, fn29p0, priceLine]
    rw [zpow_neg, zpow_two, one_div]
  rw [intervalIntegral.integral_congr hcongr]
  have hftc : ∀ s ∈ Set.uIcc (1 + fn29τ2 T) 1,
      HasDerivAt (fun x : ℝ => -x⁻¹) (s ^ (-2 : ℤ)) s := by
    intro s hs
    have hs0 : s ≠ 0 := by
      rcases le_total (1 + fn29τ2 T) 1 with h | h
      · rw [Set.uIcc_of_le h] at hs
        linarith [hs.1]
      · rw [Set.uIcc_of_ge h] at hs
        linarith [hs.2]
    have h := ((hasDerivAt_id' s).inv hs0).neg
    convert h using 1
    rw [zpow_neg, zpow_two]
    field_simp
  have hint : IntervalIntegrable (fun s : ℝ => s ^ (-2 : ℤ)) volume (1 + fn29τ2 T) 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.zpow₀
    · exact continuousOn_id
    · intro s hs
      rcases le_total (1 + fn29τ2 T) 1 with h | h
      · rw [Set.uIcc_of_le h] at hs
        exact Or.inr (by linarith [hs.1])
      · rw [Set.uIcc_of_ge h] at hs
        exact Or.inr (by linarith [hs.2])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint]
  field_simp
  ring

/-- AV-based deadweight loss for tax 2. -/
theorem fn29_dwl_av2_eq {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    -areaVariation (fn29Demand fn29α fn29β) fn29p0 1 1 (1 + fn29τ2 T) fn29w -
      fn29τ2 T * fn29Demand fn29α fn29β (fn29p2 (fn29τ2 T)) fn29w 1 =
      fn29DwlAV2 (fn29τ2 T) := by
  have hτ := fn29τ2_pos hT hT'
  have hτ1 : 1 + fn29τ2 T ≠ 0 := by linarith
  rw [fn29_av2_eq hT hT', fn29_demand2_one hT hT', fn29DwlAV2]
  field_simp
  ring

/-! ## Closed forms in the revenue `T` -/

/-- `DWL₁^{EV}` as a function of revenue `T`. -/
noncomputable def fn29DwlEV1T (T : ℝ) : ℝ :=
  19 / 4 * (1 - (40 * T / 19) / 10 - (1 - 40 * T / 19) ^ (1 / 10 : ℝ))

/-- `DWL₁^{CV}` as a function of revenue `T`. -/
noncomputable def fn29DwlCV1T (T : ℝ) : ℝ :=
  (19 / 4 - T) * (1 - 40 * T / 19) ^ (-(1 / 10 : ℝ)) - 19 / 4

/-- `DWL₁^{AV}` as a function of revenue `T`. -/
noncomputable def fn29DwlAV1T (T : ℝ) : ℝ :=
  -19 / 40 * Real.log (1 - 40 * T / 19) - T

/-- `DWL₂^{EV}` as a function of revenue `T`. -/
noncomputable def fn29DwlEV2T (T : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - 4 * T)) / 2

/-- `DWL₂^{CV}` as a function of revenue `T`. -/
noncomputable def fn29DwlCV2T (T : ℝ) : ℝ :=
  (1 - 2 * T - Real.sqrt (1 - 4 * T)) / 2

/-- `DWL₂^{AV}` as a function of revenue `T`. -/
noncomputable def fn29DwlAV2T (T : ℝ) : ℝ := fn29DwlCV2T T

theorem fn29_one_add_τ1 {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    1 + fn29τ1 T = 19 / (19 - 40 * T) := by
  unfold fn29τ1
  field_simp
  ring

theorem fn29_one_sub_z_pos {T : ℝ} (hT' : T ≤ 1 / 8) : 0 < 1 - 40 * T / 19 := by
  linarith

theorem fn29DwlEV1T_eq {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    fn29DwlEV1 (fn29τ1 T) = fn29DwlEV1T T := by
  have h1 := fn29_one_add_τ1 hT hT'
  have hz := fn29_one_sub_z_pos hT'
  have hpow : (1 + fn29τ1 T) ^ (-(1 / 10 : ℝ)) = (1 - 40 * T / 19) ^ (1 / 10 : ℝ) := by
    rw [h1, Real.rpow_neg (by positivity : 0 < 19 / (19 - 40 * T)),
      Real.div_rpow (by norm_num : (0 : ℝ) ≤ 19) (by linarith : 0 ≤ 19 - 40 * T)]
    have h19 : (19 : ℝ) ^ (1 / 10 : ℝ) ≠ 0 := by positivity
    have hpow' : (1 - 40 * T / 19) ^ (1 / 10 : ℝ) =
        (19 - 40 * T) ^ (1 / 10 : ℝ) / (19 : ℝ) ^ (1 / 10 : ℝ) := by
      rw [show 1 - 40 * T / 19 = (19 - 40 * T) / 19 by ring,
        Real.div_rpow (by linarith : 0 ≤ 19 - 40 * T) (by norm_num : (0 : ℝ) ≤ 19)]
    rw [hpow']
    field_simp
  rw [fn29DwlEV1, fn29DwlEV1T, h1, hpow]
  field_simp
  ring

theorem fn29DwlCV1T_eq {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    fn29DwlCV1 (fn29τ1 T) = fn29DwlCV1T T := by
  have h1 := fn29_one_add_τ1 hT hT'
  have hz := fn29_one_sub_z_pos hT'
  have hpow1 : (1 + fn29τ1 T) ^ (1 / 10 : ℝ) = (1 - 40 * T / 19) ^ (-(1 / 10 : ℝ)) := by
    rw [h1, Real.rpow_neg (by positivity : 0 < 19 / (19 - 40 * T))]
    rw [show 1 - 40 * T / 19 = (19 / (19 - 40 * T))⁻¹ by field_simp, Real.rpow_neg (by positivity),
      inv_inv]
  have hpow2 : (1 + fn29τ1 T) ^ (-(9 / 10 : ℝ)) =
      (1 - 40 * T / 19) ^ (9 / 10 : ℝ) := by
    rw [h1, Real.rpow_neg (by positivity : 0 < 19 / (19 - 40 * T)),
      show 1 - 40 * T / 19 = (19 / (19 - 40 * T))⁻¹ by field_simp, Real.rpow_neg (by positivity),
      inv_inv]
  have hprod : (1 - 40 * T / 19) ^ (9 / 10 : ℝ) / (19 - 40 * T) =
      (1 - 40 * T / 19) ^ (-(1 / 10 : ℝ)) / 19 := by
    have h := Real.rpow_add hz (9 / 10 : ℝ) (-(1 / 10 : ℝ))
    norm_num at h
    have h' : (1 - 40 * T / 19) ^ (9 / 10 : ℝ) * (1 - 40 * T / 19) ^ (-(1 / 10 : ℝ)) = 1 := by
      rw [← h, Real.rpow_zero]
    have hz' : 1 - 40 * T / 19 = (19 - 40 * T) / 19 := by ring
    rw [hz'] at h' ⊢
    rw [Real.div_rpow (by linarith : 0 ≤ 19 - 40 * T) (by norm_num : (0 : ℝ) ≤ 19)] at h' ⊢
    field_simp at h' ⊢
    nlinarith [h']
  rw [fn29DwlCV1, fn29DwlCV1T, h1, hpow1, hpow2]
  unfold fn29τ1
  field_simp at hprod ⊢
  nlinarith [hprod]

theorem fn29DwlAV1T_eq {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    fn29DwlAV1 (fn29τ1 T) = fn29DwlAV1T T := by
  have h1 := fn29_one_add_τ1 hT hT'
  have hz := fn29_one_sub_z_pos hT'
  have hlog : Real.log (1 + fn29τ1 T) = -Real.log (1 - 40 * T / 19) := by
    rw [h1, show 1 - 40 * T / 19 = (19 / (19 - 40 * T))⁻¹ by field_simp, Real.log_inv]
  rw [fn29DwlAV1, fn29DwlAV1T, h1, hlog]
  unfold fn29τ1
  field_simp
  ring

theorem fn29_one_add_τ2_inv {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    1 / (1 + fn29τ2 T) = (1 + Real.sqrt (1 - 4 * T)) / 2 := by
  have hτ := fn29τ2_pos hT hT'
  have hs : Real.sqrt (1 - 4 * T) ^ 2 = 1 - 4 * T := Real.sq_sqrt (by linarith)
  have hden : 0 < 1 - 2 * T + Real.sqrt (1 - 4 * T) := by
    have := Real.sqrt_nonneg (1 - 4 * T)
    linarith
  unfold fn29τ2
  field_simp
  nlinarith

theorem fn29DwlEV2T_eq {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    fn29DwlEV2 (fn29τ2 T) = fn29DwlEV2T T := by
  have hτ := fn29τ2_pos hT hT'
  have hτ1 : 1 + fn29τ2 T ≠ 0 := by linarith
  have hinv := fn29_one_add_τ2_inv hT hT'
  rw [fn29DwlEV2, fn29DwlEV2T]
  have : fn29τ2 T / (1 + fn29τ2 T) = 1 - 1 / (1 + fn29τ2 T) := by field_simp
  rw [this, hinv]
  ring

theorem fn29DwlCV2T_eq {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    fn29DwlCV2 (fn29τ2 T) = fn29DwlCV2T T := by
  have hs : Real.sqrt (1 - 4 * T) ^ 2 = 1 - 4 * T := Real.sq_sqrt (by linarith)
  rw [fn29DwlCV2, fn29DwlCV2T, ← fn29DwlEV2, fn29DwlEV2T_eq hT hT', fn29DwlEV2T]
  nlinarith [hs]

theorem fn29DwlAV2T_eq {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    fn29DwlAV2 (fn29τ2 T) = fn29DwlAV2T T :=
  fn29DwlCV2T_eq hT hT'

/-! ## Second-order expansions in the revenue `T` -/

/-- Derivative of `u(T) = 1 - 40T/19` near `0`. -/
theorem fn29_u_hasDerivAt (T : ℝ) : HasDerivAt (fun T : ℝ => 1 - 40 * T / 19) (-(40 / 19)) T := by
  have h := ((hasDerivAt_id' T).const_mul (40 : ℝ)).div_const 19 |>.const_sub 1
  convert h using 1
  ring

/-- Derivative of `v(T) = 1 - 4T` near `0`. -/
theorem fn29_v_hasDerivAt (T : ℝ) : HasDerivAt (fun T : ℝ => 1 - 4 * T) (-4) T := by
  have h := ((hasDerivAt_id' T).const_mul (4 : ℝ)).const_sub 1
  convert h using 1
  ring

/-- Expansion of `DWL₁^{EV}(T)`: `(18/19) T² + o(T²)`. -/
theorem fn29DwlEV1T_expansion :
    (fun T => fn29DwlEV1T T - (18 / 19 : ℝ) * T ^ 2) =o[𝓝 0] fun T => T ^ 2 := by
  set u : ℝ → ℝ := fun T => 1 - 40 * T / 19 with hu
  set H : ℝ → ℝ := fun T => -1 + (u T) ^ (-(9 / 10 : ℝ)) with hH
  have hD : ∀ᶠ T in 𝓝 (0 : ℝ), HasDerivAt fn29DwlEV1T (H T) T := by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 19 / 40 by norm_num)] with T hT
    have huT : 0 < u T := by
      simp only [hu]
      linarith
    have h1 := (fn29_u_hasDerivAt T).rpow_const (p := (1 / 10 : ℝ)) (Or.inl huT.ne')
    have h2 := ((hasDerivAt_id' T).const_sub (19 / 4 : ℝ)).sub (h1.const_mul (19 / 4 : ℝ))
    convert h2 using 1
    · funext s
      simp only [fn29DwlEV1T, hu]
      ring
    · simp only [hH]
      field_simp
      ring
  have hH' : HasDerivAt H ((36 / 19 : ℝ)) 0 := by
    have hu0 : u 0 = 1 := by simp [hu]
    have h1 := (fn29_u_hasDerivAt 0).rpow_const (p := -(9 / 10 : ℝ))
      (Or.inl (by rw [hu0]; norm_num))
    have h2 := h1.const_add (-1 : ℝ)
    convert h2 using 1
    · funext s
      simp only [hH]
    · rw [hu0]
      norm_num
  have h := last_quadratic_of_deriv hD hH' (by simp [fn29DwlEV1T, hu])
    (by simp [hH, hu])
  simpa using h

/-- Expansion of `DWL₁^{CV}(T)`: `(18/19) T² + o(T²)`. -/
theorem fn29DwlCV1T_expansion :
    (fun T => fn29DwlCV1T T - (18 / 19 : ℝ) * T ^ 2) =o[𝓝 0] fun T => T ^ 2 := by
  set u : ℝ → ℝ := fun T => 1 - 40 * T / 19 with hu
  set H : ℝ → ℝ := fun T => -(u T) ^ (-(1 / 10 : ℝ)) +
    (1 - 4 * T / 19) * (u T) ^ (-(11 / 10 : ℝ)) with hH
  have hD : ∀ᶠ T in 𝓝 (0 : ℝ), HasDerivAt fn29DwlCV1T (H T) T := by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 19 / 40 by norm_num)] with T hT
    have huT : 0 < u T := by
      simp only [hu]
      linarith
    have h1 := (fn29_u_hasDerivAt T).rpow_const (p := -(1 / 10 : ℝ)) (Or.inl huT.ne')
    have h2 := ((hasDerivAt_id' T).const_sub (19 / 4 : ℝ)).mul h1 |>.sub_const (19 / 4 : ℝ)
    convert h2 using 1
    · funext s
      simp only [fn29DwlCV1T, hu]
    · simp only [hH]
      have hpow : (u T) ^ (-(11 / 10 : ℝ)) = (u T) ^ (-(1 / 10 : ℝ)) / u T := by
        rw [Real.rpow_sub huT, Real.rpow_one]
        norm_num
      rw [hpow]
      field_simp
      ring
  have hH' : HasDerivAt H ((36 / 19 : ℝ)) 0 := by
    have hu0 : u 0 = 1 := by simp [hu]
    have h1 := (fn29_u_hasDerivAt 0).rpow_const (p := -(1 / 10 : ℝ))
      (Or.inl (by rw [hu0]; norm_num))
    have h2 := (fn29_u_hasDerivAt 0).rpow_const (p := -(11 / 10 : ℝ))
      (Or.inl (by rw [hu0]; norm_num))
    have h3 := (((hasDerivAt_id' (0 : ℝ)).const_mul (4 : ℝ)).div_const 19 |>.const_sub 1).mul h2
    have h4 := h1.neg.add h3
    convert h4 using 1
    · funext s
      simp only [hH]
    · rw [hu0]
      norm_num
  have h := last_quadratic_of_deriv hD hH' (by simp [fn29DwlCV1T, hu])
    (by simp [hH, hu])
  simpa using h

/-- Expansion of `DWL₁^{AV}(T)`: `(20/19) T² + o(T²)`. -/
theorem fn29DwlAV1T_expansion :
    (fun T => fn29DwlAV1T T - (20 / 19 : ℝ) * T ^ 2) =o[𝓝 0] fun T => T ^ 2 := by
  set u : ℝ → ℝ := fun T => 1 - 40 * T / 19 with hu
  set H : ℝ → ℝ := fun T => (u T)⁻¹ - 1 with hH
  have hD : ∀ᶠ T in 𝓝 (0 : ℝ), HasDerivAt fn29DwlAV1T (H T) T := by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 19 / 40 by norm_num)] with T hT
    have huT : 0 < u T := by
      simp only [hu]
      linarith
    have h1 := (fn29_u_hasDerivAt T).log huT.ne'
    have h2 := (h1.const_mul (-(19 / 40 : ℝ))).sub (hasDerivAt_id' T)
    convert h2 using 1
    · funext s
      simp only [fn29DwlAV1T, hu]
    · simp only [hH]
      field_simp
  have hH' : HasDerivAt H ((40 / 19 : ℝ)) 0 := by
    have hu0 : u 0 = 1 := by simp [hu]
    have h1 := (fn29_u_hasDerivAt 0).inv (by rw [hu0]; norm_num)
    have h2 := h1.sub_const 1
    convert h2 using 1
    · funext s
      simp only [hH]
    · rw [hu0]
      norm_num
  have h := last_quadratic_of_deriv hD hH' (by simp [fn29DwlAV1T, hu])
    (by simp [hH, hu])
  simpa using h

/-- Expansion of `DWL₂^{EV}(T)`: `T + T² + o(T²)`. -/
theorem fn29DwlEV2T_expansion :
    (fun T => fn29DwlEV2T T - T - (1 : ℝ) * T ^ 2) =o[𝓝 0] fun T => T ^ 2 := by
  set v : ℝ → ℝ := fun T => 1 - 4 * T with hv
  set H : ℝ → ℝ := fun T => (Real.sqrt (v T))⁻¹ with hH
  have hD : ∀ᶠ T in 𝓝 (0 : ℝ), HasDerivAt fn29DwlEV2T (H T) T := by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)] with T hT
    have hvT : 0 < v T := by
      simp only [hv]
      linarith
    have hs : Real.sqrt (v T) ≠ 0 := (Real.sqrt_pos.2 hvT).ne'
    have h1 := (fn29_v_hasDerivAt T).sqrt hvT.ne'
    have h2 := (h1.const_sub 1).div_const 2
    convert h2 using 1
    · funext s
      simp only [fn29DwlEV2T, hv]
    · simp only [hH]
      field_simp
  have hH' : HasDerivAt H ((2 : ℝ)) 0 := by
    have hv0 : v 0 = 1 := by simp [hv]
    have hs0 : Real.sqrt (v 0) = 1 := by rw [hv0, Real.sqrt_one]
    have h1 := (fn29_v_hasDerivAt 0).sqrt (by rw [hv0]; norm_num)
    have h2 := h1.inv (by rw [hs0]; norm_num)
    convert h2 using 1
    · funext s
      simp only [hH]
    · rw [hs0]
      norm_num
  have h := econ_second_order_taylor hD hH'
  simpa [fn29DwlEV2T, hH, hv] using h

/-- Expansion of `DWL₂^{CV}(T)`: `T² + o(T²)`. -/
theorem fn29DwlCV2T_expansion :
    (fun T => fn29DwlCV2T T - (1 : ℝ) * T ^ 2) =o[𝓝 0] fun T => T ^ 2 := by
  set v : ℝ → ℝ := fun T => 1 - 4 * T with hv
  set H : ℝ → ℝ := fun T => -1 + (Real.sqrt (v T))⁻¹ with hH
  have hD : ∀ᶠ T in 𝓝 (0 : ℝ), HasDerivAt fn29DwlCV2T (H T) T := by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)] with T hT
    have hvT : 0 < v T := by
      simp only [hv]
      linarith
    have hs : Real.sqrt (v T) ≠ 0 := (Real.sqrt_pos.2 hvT).ne'
    have h1 := (fn29_v_hasDerivAt T).sqrt hvT.ne'
    have h2 := ((h1.const_sub 1).sub ((hasDerivAt_id' T).const_mul (2 : ℝ))).div_const 2
    convert h2 using 1
    · funext s
      simp only [fn29DwlCV2T, hv]
    · simp only [hH]
      field_simp
  have hH' : HasDerivAt H ((2 : ℝ)) 0 := by
    have hv0 : v 0 = 1 := by simp [hv]
    have hs0 : Real.sqrt (v 0) = 1 := by rw [hv0, Real.sqrt_one]
    have h1 := (fn29_v_hasDerivAt 0).sqrt (by rw [hv0]; norm_num)
    have h2 := (h1.inv (by rw [hs0]; norm_num)).const_add (-1 : ℝ)
    convert h2 using 1
    · funext s
      simp only [hH]
    · rw [hs0]
      norm_num
  have h := last_quadratic_of_deriv hD hH' (by simp [fn29DwlCV2T, hv])
    (by simp [hH, hv])
  simpa using h

/-- Expansion of `DWL₂^{AV}(T)`: `T² + o(T²)`. -/
theorem fn29DwlAV2T_expansion :
    (fun T => fn29DwlAV2T T - (1 : ℝ) * T ^ 2) =o[𝓝 0] fun T => T ^ 2 :=
  fn29DwlCV2T_expansion

/-! ## Asymptotic strict ranking and the Footnote 29 reversal -/

/-- If `F(T) = c₁ T + d₁ T² + o(T²)` and `G(T) = c₂ T + d₂ T² + o(T²)` at `0`, and either
`c₁ < c₂` or `c₁ = c₂` with `d₁ < d₂`, then `F(T) < G(T)` for all sufficiently small `T > 0`. -/
theorem eventually_lt_of_taylor2 {F G : ℝ → ℝ} {c₁ d₁ c₂ d₂ : ℝ}
    (hlt : c₁ < c₂ ∨ (c₁ = c₂ ∧ d₁ < d₂))
    (hF : (fun T => F T - c₁ * T - d₁ * T ^ 2) =o[𝓝 0] fun T => T ^ 2)
    (hG : (fun T => G T - c₂ * T - d₂ * T ^ 2) =o[𝓝 0] fun T => T ^ 2) :
    ∀ᶠ T in 𝓝[>] (0 : ℝ), F T < G T := by
  have hF' := hF.mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hG' := hG.mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  rcases hlt with hc | ⟨hc, hd⟩
  · -- Linear coefficients differ: `ε = (c₂ - c₁)/4` absorbs both remainders on `(0, 1)`,
    -- and `T < (c₂ - c₁)/(4(|d₁ - d₂| + 1))` absorbs the quadratic gap.
    set ε := (c₂ - c₁) / 4 with hε
    have hε0 : 0 < ε := by positivity
    have hden : 0 < 4 * (|d₁ - d₂| + 1) := by positivity
    have hbound : 0 < (c₂ - c₁) / (4 * (|d₁ - d₂| + 1)) := div_pos hc hden
    filter_upwards [hF'.def hε0, hG'.def hε0, self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hbound)]
      with T hFT hGT hT0 hT1
    have hT : 0 < T := hT0
    have hTsq : T ^ 2 ≤ T := by nlinarith
    have hFabs : |F T - c₁ * T - d₁ * T ^ 2| ≤ ε * T := by
      have := hFT
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow] at this
      exact this.trans (mul_le_mul_of_nonneg_left hTsq hε0.le)
    have hGabs : |G T - c₂ * T - d₂ * T ^ 2| ≤ ε * T := by
      have := hGT
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow] at this
      exact this.trans (mul_le_mul_of_nonneg_left hTsq hε0.le)
    have hquad : |d₁ - d₂| * T ≤ (c₂ - c₁) / 4 := by
      have h1 : T < (c₂ - c₁) / (4 * (|d₁ - d₂| + 1)) := hT1
      rw [lt_div_iff₀ hden] at h1
      have h2 : |d₁ - d₂| ≤ |d₁ - d₂| + 1 := by linarith
      have h3 : |d₁ - d₂| * T ≤ (|d₁ - d₂| + 1) * T :=
        mul_le_mul_of_nonneg_right h2 hT.le
      nlinarith
    have hF' := (abs_le.mp hFabs).2
    have hG' := (abs_le.mp hGabs).1
    have hD : d₁ * T ^ 2 - d₂ * T ^ 2 ≤ |d₁ - d₂| * T ^ 2 := by
      have := le_abs_self (d₁ - d₂)
      nlinarith [sq_nonneg T]
    have hD' : |d₁ - d₂| * T ^ 2 ≤ (c₂ - c₁) / 4 * T := by
      have := mul_le_mul_of_nonneg_right hquad hT.le
      nlinarith
    nlinarith
  · -- Equal linear coefficients, strictly smaller quadratic coefficient.
    set ε := (d₂ - d₁) / 4 with hε
    have hε0 : 0 < ε := by positivity
    filter_upwards [hF'.def hε0, hG'.def hε0, self_mem_nhdsWithin] with T hFT hGT hT0
    have hT : 0 < T := hT0
    have hFabs : |F T - c₁ * T - d₁ * T ^ 2| ≤ ε * T ^ 2 := by
      simpa [Real.norm_eq_abs, abs_pow] using hFT
    have hGabs : |G T - c₂ * T - d₂ * T ^ 2| ≤ ε * T ^ 2 := by
      simpa [Real.norm_eq_abs, abs_pow] using hGT
    have hF' := (abs_le.mp hFabs).2
    have hG' := (abs_le.mp hGabs).1
    have hTsq : 0 < T ^ 2 := sq_pos_of_pos hT
    nlinarith

/-- Convert an eventual inequality on `𝓝[>] 0` into an explicit interval `(0, δ)`. -/
theorem exists_pos_forall_Ioo_of_eventually {P : ℝ → Prop}
    (h : ∀ᶠ T in 𝓝[>] (0 : ℝ), P T) :
    ∃ δ > 0, ∀ T ∈ Set.Ioo 0 δ, P T := by
  obtain ⟨δ, hδ, hsub⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp h
  exact ⟨δ, hδ, fun T hT => hsub hT⟩

/-- **Footnote 29** (MWG, p. 90), measure (3.I.5). For the three-good utility
`u(x) = x₁^(1/10) (x₃ + 2√x₂)^(9/10)` on `ℝ³_+`, base prices `p⁰ = (1, 1, 1)` and wealth
`w = 15/4` (full income `W = 19/4`), there is `δ > 0` such that for every revenue `0 < T < δ`,
the tax on good 1 at rate `t(T)` and the tax on good 2 at rate `s(T)` both raise revenue `T`,
the true deadweight loss (3.I.5) of tax 1 is strictly smaller than that of tax 2 (equivalently
the consumer strictly prefers tax 1), while the area-variation deadweight loss strictly ranks
tax 2 better than tax 1. -/
theorem footnote_3_I_29_ev :
    ∃ δ > 0, ∀ T ∈ Set.Ioo 0 δ,
      0 < fn29τ1 T ∧ 0 < fn29τ2 T ∧
      fn29τ1 T * fn29Demand fn29α fn29β (fn29p1 (fn29τ1 T)) fn29w 0 = T ∧
      fn29τ2 T * fn29Demand fn29α fn29β (fn29p2 (fn29τ2 T)) fn29w 1 = T ∧
      (-T - equivalentVariation (fn29Utility fn29α fn29β) fn29p0 (fn29p1 (fn29τ1 T)) fn29w <
        -T - equivalentVariation (fn29Utility fn29α fn29β) fn29p0 (fn29p2 (fn29τ2 T)) fn29w) ∧
      (-areaVariation (fn29Demand fn29α fn29β) fn29p0 1 1 (1 + fn29τ2 T) fn29w -
          fn29τ2 T * fn29Demand fn29α fn29β (fn29p2 (fn29τ2 T)) fn29w 1 <
        -areaVariation (fn29Demand fn29α fn29β) fn29p0 0 1 (1 + fn29τ1 T) fn29w -
          fn29τ1 T * fn29Demand fn29α fn29β (fn29p1 (fn29τ1 T)) fn29w 0) ∧
      indirectUtility (fn29Utility fn29α fn29β) (fn29p2 (fn29τ2 T)) fn29w <
        indirectUtility (fn29Utility fn29α fn29β) (fn29p1 (fn29τ1 T)) fn29w := by
  have hEV1 : (fun T => fn29DwlEV1T T - (0 : ℝ) * T - (18 / 19 : ℝ) * T ^ 2) =o[𝓝 0]
      fun T => T ^ 2 := by
    simpa using fn29DwlEV1T_expansion
  have hEV2 : (fun T => fn29DwlEV2T T - (1 : ℝ) * T - (1 : ℝ) * T ^ 2) =o[𝓝 0]
      fun T => T ^ 2 := fn29DwlEV2T_expansion
  have hltEV := exists_pos_forall_Ioo_of_eventually
    (eventually_lt_of_taylor2 (Or.inl (by norm_num : (0 : ℝ) < 1)) hEV1 hEV2)
  have hAV1 : (fun T => fn29DwlAV1T T - (0 : ℝ) * T - (20 / 19 : ℝ) * T ^ 2) =o[𝓝 0]
      fun T => T ^ 2 := by
    simpa using fn29DwlAV1T_expansion
  have hAV2 : (fun T => fn29DwlAV2T T - (0 : ℝ) * T - (1 : ℝ) * T ^ 2) =o[𝓝 0]
      fun T => T ^ 2 := by
    simpa using fn29DwlAV2T_expansion
  have hltAV := exists_pos_forall_Ioo_of_eventually
    (eventually_lt_of_taylor2 (Or.inr ⟨rfl, by norm_num⟩) hAV2 hAV1)
  obtain ⟨δ₁, hδ₁, hEV⟩ := hltEV
  obtain ⟨δ₂, hδ₂, hAV⟩ := hltAV
  refine ⟨min (1 / 8) (min δ₁ δ₂), by positivity, fun T hT => ?_⟩
  have hT0 : 0 < T := hT.1
  have hT8 : T ≤ 1 / 8 := le_of_lt (lt_of_lt_of_le hT.2 (min_le_left _ _))
  have hTδ₁ : T < δ₁ := lt_of_lt_of_le hT.2 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hTδ₂ : T < δ₂ := lt_of_lt_of_le hT.2 (le_trans (min_le_right _ _) (min_le_right _ _))
  have hτ1 := fn29τ1_pos hT0 hT8
  have hτ2 := fn29τ2_pos hT0 hT8
  have hrev1 := fn29_revenue1 hT0 hT8
  have hrev2 := fn29_revenue2 hT0 hT8
  have hev1 : -T - equivalentVariation (fn29Utility fn29α fn29β) fn29p0
      (fn29p1 (fn29τ1 T)) fn29w = fn29DwlEV1T T := by
    rw [← fn29DwlEV1T_eq hT0 hT8, ← fn29_dwl_ev1_eq hτ1.le]
    ring
  have hev2 : -T - equivalentVariation (fn29Utility fn29α fn29β) fn29p0
      (fn29p2 (fn29τ2 T)) fn29w = fn29DwlEV2T T := by
    rw [← fn29DwlEV2T_eq hT0 hT8, ← fn29_dwl_ev2_eq hT0 hT8]
    ring
  have hav1 : -areaVariation (fn29Demand fn29α fn29β) fn29p0 0 1 (1 + fn29τ1 T) fn29w -
      fn29τ1 T * fn29Demand fn29α fn29β (fn29p1 (fn29τ1 T)) fn29w 0 = fn29DwlAV1T T := by
    rw [← fn29DwlAV1T_eq hT0 hT8, ← fn29_dwl_av1_eq hτ1.le]
  have hav2 : -areaVariation (fn29Demand fn29α fn29β) fn29p0 1 1 (1 + fn29τ2 T) fn29w -
      fn29τ2 T * fn29Demand fn29α fn29β (fn29p2 (fn29τ2 T)) fn29w 1 = fn29DwlAV2T T := by
    rw [← fn29DwlAV2T_eq hT0 hT8, ← fn29_dwl_av2_eq hT0 hT8]
  have hdwl : -T - equivalentVariation (fn29Utility fn29α fn29β) fn29p0
      (fn29p1 (fn29τ1 T)) fn29w < -T - equivalentVariation (fn29Utility fn29α fn29β) fn29p0
      (fn29p2 (fn29τ2 T)) fn29w := by
    rw [hev1, hev2]
    exact hEV T ⟨hT0, hTδ₁⟩
  have hcmp := two_taxes_compare (representsOn_utilityPref (nonnegOrthant 3) _)
    (fn29Utility_continuousOn fn29α_pos.le fn29α_lt.le)
    (fn29Utility_lns fn29α_pos fn29α_lt fn29β_pos) fn29p0_pos
    (fn29p1_pos hτ1.le) (fn29p2_pos hτ2.le) fn29w_pos T
  refine ⟨hτ1, hτ2, hrev1, hrev2, hdwl, ?_, hcmp.mpr hdwl⟩
  rw [hav1, hav2]
  exact hAV T ⟨hT0, hTδ₂⟩

/-- **Footnote 29** (MWG, p. 90), measure (3.I.6). The same strict reversal holds for the
deadweight loss measured at the pretax utility `u⁰`: `-CV - τ h_l(p^l, u⁰)`, with `h` given by
the project's `hicksianOf`. -/
theorem footnote_3_I_29_cv :
    ∃ δ > 0, ∀ T ∈ Set.Ioo 0 δ,
      0 < fn29τ1 T ∧ 0 < fn29τ2 T ∧
      fn29τ1 T * fn29Demand fn29α fn29β (fn29p1 (fn29τ1 T)) fn29w 0 = T ∧
      fn29τ2 T * fn29Demand fn29α fn29β (fn29p2 (fn29τ2 T)) fn29w 1 = T ∧
      (-compensatingVariation (fn29Utility fn29α fn29β) fn29p0 (fn29p1 (fn29τ1 T)) fn29w -
          fn29τ1 T * hicksianOf (fn29Utility fn29α fn29β) (fn29Demand fn29α fn29β)
            (fn29p1 (fn29τ1 T)) (indirectUtility (fn29Utility fn29α fn29β) fn29p0 fn29w) 0 <
        -compensatingVariation (fn29Utility fn29α fn29β) fn29p0 (fn29p2 (fn29τ2 T)) fn29w -
          fn29τ2 T * hicksianOf (fn29Utility fn29α fn29β) (fn29Demand fn29α fn29β)
            (fn29p2 (fn29τ2 T)) (indirectUtility (fn29Utility fn29α fn29β) fn29p0 fn29w) 1) ∧
      (-areaVariation (fn29Demand fn29α fn29β) fn29p0 1 1 (1 + fn29τ2 T) fn29w -
          fn29τ2 T * fn29Demand fn29α fn29β (fn29p2 (fn29τ2 T)) fn29w 1 <
        -areaVariation (fn29Demand fn29α fn29β) fn29p0 0 1 (1 + fn29τ1 T) fn29w -
          fn29τ1 T * fn29Demand fn29α fn29β (fn29p1 (fn29τ1 T)) fn29w 0) := by
  have hCV1 : (fun T => fn29DwlCV1T T - (0 : ℝ) * T - (18 / 19 : ℝ) * T ^ 2) =o[𝓝 0]
      fun T => T ^ 2 := by
    simpa using fn29DwlCV1T_expansion
  have hCV2 : (fun T => fn29DwlCV2T T - (0 : ℝ) * T - (1 : ℝ) * T ^ 2) =o[𝓝 0]
      fun T => T ^ 2 := by
    simpa using fn29DwlCV2T_expansion
  have hltCV := exists_pos_forall_Ioo_of_eventually
    (eventually_lt_of_taylor2 (Or.inr ⟨rfl, by norm_num⟩) hCV1 hCV2)
  have hAV1 : (fun T => fn29DwlAV1T T - (0 : ℝ) * T - (20 / 19 : ℝ) * T ^ 2) =o[𝓝 0]
      fun T => T ^ 2 := by
    simpa using fn29DwlAV1T_expansion
  have hAV2 : (fun T => fn29DwlAV2T T - (0 : ℝ) * T - (1 : ℝ) * T ^ 2) =o[𝓝 0]
      fun T => T ^ 2 := by
    simpa using fn29DwlAV2T_expansion
  have hltAV := exists_pos_forall_Ioo_of_eventually
    (eventually_lt_of_taylor2 (Or.inr ⟨rfl, by norm_num⟩) hAV2 hAV1)
  obtain ⟨δ₁, hδ₁, hCV⟩ := hltCV
  obtain ⟨δ₂, hδ₂, hAV⟩ := hltAV
  refine ⟨min (1 / 8) (min δ₁ δ₂), by positivity, fun T hT => ?_⟩
  have hT0 : 0 < T := hT.1
  have hT8 : T ≤ 1 / 8 := le_of_lt (lt_of_lt_of_le hT.2 (min_le_left _ _))
  have hTδ₁ : T < δ₁ := lt_of_lt_of_le hT.2 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hTδ₂ : T < δ₂ := lt_of_lt_of_le hT.2 (le_trans (min_le_right _ _) (min_le_right _ _))
  have hτ1 := fn29τ1_pos hT0 hT8
  have hτ2 := fn29τ2_pos hT0 hT8
  have hrev1 := fn29_revenue1 hT0 hT8
  have hrev2 := fn29_revenue2 hT0 hT8
  have hdcv : -compensatingVariation (fn29Utility fn29α fn29β) fn29p0 (fn29p1 (fn29τ1 T)) fn29w -
      fn29τ1 T * hicksianOf (fn29Utility fn29α fn29β) (fn29Demand fn29α fn29β)
        (fn29p1 (fn29τ1 T)) (indirectUtility (fn29Utility fn29α fn29β) fn29p0 fn29w) 0 <
      -compensatingVariation (fn29Utility fn29α fn29β) fn29p0 (fn29p2 (fn29τ2 T)) fn29w -
      fn29τ2 T * hicksianOf (fn29Utility fn29α fn29β) (fn29Demand fn29α fn29β)
        (fn29p2 (fn29τ2 T)) (indirectUtility (fn29Utility fn29α fn29β) fn29p0 fn29w) 1 := by
    rw [fn29_dwl_cv1_eq hτ1.le, fn29_dwl_cv2_eq hT0 hT8, fn29DwlCV1T_eq hT0 hT8,
      fn29DwlCV2T_eq hT0 hT8]
    exact hCV T ⟨hT0, hTδ₁⟩
  refine ⟨hτ1, hτ2, hrev1, hrev2, hdcv, ?_⟩
  rw [fn29_dwl_av1_eq hτ1.le, fn29_dwl_av2_eq hT0 hT8, fn29DwlAV1T_eq hT0 hT8,
    fn29DwlAV2T_eq hT0 hT8]
  exact hAV T ⟨hT0, hTδ₂⟩

end MWG.ClassicalDemand




