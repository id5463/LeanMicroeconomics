/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import MWGClassicalDemand.Footnote29Basic

/-! Global duality and expenditure formulas for the Footnote 29 example. -/

namespace MWG.ClassicalDemand

open MWG.ConsumerChoice Kreps.PreferenceProperties Filter Topology Asymptotics


/-- At the critical wealth, the corner indirect utility equals `ū*(p)`. -/
theorem fn29IndirectCorner_critWealth {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) :
    fn29IndirectCorner α β p (fn29CritWealth α β p) = fn29CritUtil α β p := by
  have h1 : 0 < 1 - α := by linarith
  have h2 : 0 < 1 + α := by linarith
  have hp0 := hp 0
  have hp1 := hp 1
  have hp2 := hp 2
  have hw := fn29CritWealth_pos hα0 hα1 hβ hp
  have hC := fn29Const_pos hα0 hα1 hp
  have hKc := fn29Kc_pos hα0 hα1 hβ
  have hstar : fn29CritWealth α β p = (1 + α) / (1 - α) * (β ^ 2 * p 2 ^ 2 / p 1) := rfl
  have hW : fn29CritWealth α β p + β ^ 2 * p 2 ^ 2 / p 1 =
      2 * β ^ 2 * p 2 ^ 2 / ((1 - α) * p 1) := by
    rw [hstar]
    field_simp
    ring
  have hpow : (fn29CritWealth α β p) ^ ((1 + α) / 2) =
      ((1 + α) / (1 - α)) ^ ((1 + α) / 2) * (β ^ 2 * p 2 ^ 2 / p 1) ^ ((1 + α) / 2) := by
    rw [hstar, Real.mul_rpow (by positivity) (by positivity)]
  rw [fn29IndirectCorner, fn29CritUtil, hpow, fn29Const]
  have e1 : ((1 + α) / (1 - α)) ^ ((1 + α) / 2) =
      (1 + α) ^ ((1 + α) / 2) / (1 - α) ^ ((1 + α) / 2) :=
    Real.div_rpow h2.le h1.le _
  have e2 : (β ^ 2 * p 2 ^ 2 / p 1) ^ ((1 + α) / 2) =
      β ^ (1 + α) * p 2 ^ (1 + α) / p 1 ^ ((1 + α) / 2) := by
    rw [Real.div_rpow (by positivity) hp1.le, Real.mul_rpow (sq_nonneg β) (sq_nonneg (p 2)),
      ← Real.rpow_natCast β 2, ← Real.rpow_natCast (p 2) 2, ← Real.rpow_mul hβ.le,
      ← Real.rpow_mul hp2.le]
    norm_num
  rw [e1, e2]
  have hβ1 : β ^ (1 + α) = β ^ (1 - α) * β ^ (2 : ℝ) := by
    rw [← Real.rpow_add hβ, Real.rpow_two]
    congr 1
    ring
  have hp21 : p 2 ^ (1 + α) = p 2 ^ (1 - α) * p 2 ^ (2 : ℝ) := by
    rw [← Real.rpow_add hp2, Real.rpow_two]
    congr 1
    ring
  have hα1' : (1 - α) ^ ((1 + α) / 2) = (1 - α) ^ ((1 - α) / 2) * (1 - α) ^ α := by
    rw [← Real.rpow_add h1]
    congr 1
    ring
  have hp11 : p 1 ^ ((1 + α) / 2) = p 1 ^ ((1 - α) / 2) * p 1 ^ α := by
    rw [← Real.rpow_add hp1]
    congr 1
    ring
  rw [hβ1, hp21, hα1', hp11]
  field_simp
  ring

/-- At the critical wealth, the interior indirect utility also equals `ū*(p)`. -/
theorem fn29IndirectInterior_critWealth {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) :
    fn29Const α p * fn29FullIncome β p (fn29CritWealth α β p) = fn29CritUtil α β p := by
  have h1 : 0 < 1 - α := by linarith
  have hp1 := hp 1
  have hp2 := hp 2
  have hW : fn29FullIncome β p (fn29CritWealth α β p) =
      2 * β ^ 2 * p 2 ^ 2 / ((1 - α) * p 1) := by
    unfold fn29FullIncome fn29CritWealth
    field_simp
    ring
  rw [hW, fn29CritUtil]

/-- The corner expenditure base raised to `(1+α)/2` recovers the numerator. -/
theorem fn29ExpCorner_rpow {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) {ub : ℝ} (hub : 0 < ub) :
    ((ub * p 0 ^ α * p 1 ^ ((1 - α) / 2) /
      (2 * α ^ α * β ^ (1 - α) * (1 - α) ^ ((1 - α) / 2) /
        (1 + α) ^ ((1 + α) / 2))) ^ (2 / (1 + α))) ^ ((1 + α) / 2) =
      ub * p 0 ^ α * p 1 ^ ((1 - α) / 2) /
        (2 * α ^ α * β ^ (1 - α) * (1 - α) ^ ((1 - α) / 2) /
          (1 + α) ^ ((1 + α) / 2)) := by
  have hKc := fn29Kc_pos hα0 hα1 hβ
  have h2 : 0 < 1 + α := by linarith
  have hbase : 0 < ub * p 0 ^ α * p 1 ^ ((1 - α) / 2) /
      (2 * α ^ α * β ^ (1 - α) * (1 - α) ^ ((1 - α) / 2) / (1 + α) ^ ((1 + α) / 2)) := by
    have hp0 := hp 0
    have hp1 := hp 1
    positivity
  rw [← Real.rpow_mul hbase.le]
  have : 2 / (1 + α) * ((1 + α) / 2) = 1 := by field_simp
  rw [this, Real.rpow_one]

/-- For `0 < ub ≤ ū*(p)`, the expenditure lies in the corner regime `0 < e ≤ w*(p)`. -/
theorem fn29Exp_corner_spec {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) {ub : ℝ} (hub : 0 < ub)
    (hub' : ub ≤ fn29CritUtil α β p) :
    0 < fn29Exp α β p ub ∧ fn29Exp α β p ub ≤ fn29CritWealth α β p ∧
      fn29IndirectCorner α β p (fn29Exp α β p ub) = ub := by
  have h1 : 0 < 1 - α := by linarith
  have h2 : 0 < 1 + α := by linarith
  have hp0 := hp 0
  have hp1 := hp 1
  have hKc := fn29Kc_pos hα0 hα1 hβ
  have hw := fn29CritWealth_pos hα0 hα1 hβ hp
  rw [fn29Exp, if_neg (not_le.mpr hub), if_pos hub']
  set A := ub * p 0 ^ α * p 1 ^ ((1 - α) / 2) /
    (2 * α ^ α * β ^ (1 - α) * (1 - α) ^ ((1 - α) / 2) / (1 + α) ^ ((1 + α) / 2)) with hA
  have hA0 : 0 < A := by positivity
  have hW0 : 0 < A ^ (2 / (1 + α)) := Real.rpow_pos_of_pos hA0 _
  refine ⟨hW0, ?_, ?_⟩
  · rw [← fn29IndirectCorner_critWealth hα0 hα1 hβ hp, fn29IndirectCorner] at hub'
    have hden0 : 0 < p 0 ^ α * p 1 ^ ((1 - α) / 2) := by positivity
    rw [div_le_iff₀ hden0] at hub'
    have hAKc : A * (2 * α ^ α * β ^ (1 - α) * (1 - α) ^ ((1 - α) / 2) /
        (1 + α) ^ ((1 + α) / 2)) = ub * (p 0 ^ α * p 1 ^ ((1 - α) / 2)) := by
      rw [hA]
      field_simp
    have hle : (fn29CritWealth α β p) ^ ((1 + α) / 2) ≤
        (A ^ (2 / (1 + α))) ^ ((1 + α) / 2) := by
      rw [fn29ExpCorner_rpow hα0 hα1 hβ hp hub, ← hA]
      have hmul := mul_le_mul_of_nonneg_right hub' hKc.le
      rw [← mul_assoc, hAKc] at hmul
      have hden0' : 0 < p 0 ^ α * p 1 ^ ((1 - α) / 2) := hden0
      nlinarith
    exact (Real.rpow_le_rpow_iff hw.le hW0.le (show 0 < (1 + α) / 2 by positivity)).mp hle
  · rw [fn29IndirectCorner, ← hA, fn29ExpCorner_rpow hα0 hα1 hβ hp hub]
    field_simp

/-- The corner indirect utility is strictly increasing in wealth on `[0, ∞)`. -/
theorem fn29IndirectCorner_strictMono {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) :
    StrictMonoOn (fn29IndirectCorner α β p) (Set.Ici 0) := by
  have h2 : 0 < 1 + α := by linarith
  have hp0 := hp 0
  have hp1 := hp 1
  have hKc := fn29Kc_pos hα0 hα1 hβ
  intro a ha b hb hab
  unfold fn29IndirectCorner
  have hden : 0 < p 0 ^ α * p 1 ^ ((1 - α) / 2) := by positivity
  apply div_lt_div_of_pos_right _ hden
  apply mul_lt_mul_of_pos_left _ hKc
  exact Real.rpow_lt_rpow ha hab (by positivity)

/-- The interior indirect utility is strictly increasing in wealth. -/
theorem fn29IndirectInterior_strictMono {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) :
    StrictMono (fun w => fn29Const α p * fn29FullIncome β p w) := by
  have hC := fn29Const_pos hα0 hα1 hp
  intro a b hab
  unfold fn29FullIncome
  exact mul_lt_mul_of_pos_left (by linarith) hC

/-- For `ū*(p) ≤ ub`, the expenditure lies in the interior regime `w*(p) ≤ e`. -/
theorem fn29Exp_interior_spec {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) {ub : ℝ} (hub : 0 < ub)
    (hub' : fn29CritUtil α β p ≤ ub) :
    fn29CritWealth α β p ≤ fn29Exp α β p ub ∧
      fn29Const α p * fn29FullIncome β p (fn29Exp α β p ub) = ub := by
  have h1 : 0 < 1 - α := by linarith
  have hp1 := hp 1
  have hp2 := hp 2
  have hC := fn29Const_pos hα0 hα1 hp
  have hw := fn29CritWealth_pos hα0 hα1 hβ hp
  rw [fn29Exp, if_neg (not_le.mpr hub)]
  by_cases heq : ub = fn29CritUtil α β p
  · rw [if_pos (le_of_eq heq)]
    obtain ⟨hpos, hle, hveq⟩ := fn29Exp_corner_spec hα0 hα1 hβ hp hub (le_of_eq heq)
    rw [if_pos (le_of_eq heq)] at hpos hle hveq
    have hWstar : fn29IndirectCorner α β p (fn29CritWealth α β p) = ub := by
      rw [fn29IndirectCorner_critWealth hα0 hα1 hβ hp, heq]
    have hinj := (fn29IndirectCorner_strictMono hα0 hα1 hβ hp).injOn
    have hWeq : (ub * p 0 ^ α * p 1 ^ ((1 - α) / 2) /
        (2 * α ^ α * β ^ (1 - α) * (1 - α) ^ ((1 - α) / 2) /
          (1 + α) ^ ((1 + α) / 2))) ^ (2 / (1 + α)) = fn29CritWealth α β p :=
      hinj hpos.le hw.le (hveq.trans hWstar.symm)
    rw [hWeq, heq]
    exact ⟨le_rfl, fn29IndirectInterior_critWealth hα0 hα1 hβ hp⟩
  · rw [if_neg (by
      intro h
      exact heq (le_antisymm h hub'))]
    have hub'' : fn29CritUtil α β p < ub := lt_of_le_of_ne hub' (Ne.symm heq)
    constructor
    · rw [← sub_nonneg]
      have : fn29CritWealth α β p + β ^ 2 * p 2 ^ 2 / p 1 =
          fn29CritUtil α β p / fn29Const α p := by
        rw [← fn29IndirectInterior_critWealth hα0 hα1 hβ hp]
        unfold fn29FullIncome
        field_simp
      rw [le_sub_iff_add_le, this, div_le_div_iff_of_pos_right hC]
      exact hub''.le
    · unfold fn29FullIncome
      field_simp
      ring

/-- Global strict monotonicity of the closed-form indirect utility on `[0, ∞)`. -/
theorem fn29Indirect_strictMonoOn {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) :
    StrictMonoOn (fn29Indirect α β p) (Set.Ici 0) := by
  have hw := fn29CritWealth_pos hα0 hα1 hβ hp
  have hc := fn29IndirectCorner_strictMono hα0 hα1 hβ hp
  have hi := fn29IndirectInterior_strictMono hα0 hα1 hβ hp
  have heq := fn29IndirectCorner_critWealth hα0 hα1 hβ hp
  have heq' := fn29IndirectInterior_critWealth hα0 hα1 hβ hp
  intro a ha b hb hab
  by_cases hac : a ≤ fn29CritWealth α β p
  · by_cases hbc : b ≤ fn29CritWealth α β p
    · rw [fn29Indirect, fn29Indirect, if_pos hac, if_pos hbc]
      exact hc ha hb hab
    · rw [fn29Indirect, fn29Indirect, if_pos hac, if_neg hbc]
      have h1 : fn29IndirectCorner α β p a ≤ fn29CritUtil α β p := by
        rw [← heq]
        exact hc.monotoneOn ha hw hac
      have h2 : fn29CritUtil α β p < fn29Const α p * fn29FullIncome β p b := by
        rw [← heq']
        exact hi (le_of_not_ge hbc)
      linarith
  · have hbc : ¬ b ≤ fn29CritWealth α β p := fun h =>
      hac (hab.le.trans h)
    rw [fn29Indirect, fn29Indirect, if_neg hac, if_neg hbc]
    exact hi (le_of_not_ge hac) (le_of_not_ge hbc) |>.trans_le' (by
      exact hi hab)

/-- For `ub > 0`, `fn29Exp` inverts `fn29Indirect` and is nonnegative. -/
theorem fn29Indirect_exp {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) {ub : ℝ} (hub : 0 < ub) :
    0 < fn29Exp α β p ub ∧ fn29Indirect α β p (fn29Exp α β p ub) = ub := by
  by_cases hc : ub ≤ fn29CritUtil α β p
  · obtain ⟨hpos, hle, heq⟩ := fn29Exp_corner_spec hα0 hα1 hβ hp hub hc
    exact ⟨hpos, by rw [fn29Indirect, if_pos hle, heq]⟩
  · obtain ⟨hge, heq⟩ := fn29Exp_interior_spec hα0 hα1 hβ hp hub (le_of_not_ge hc)
    have hw := fn29CritWealth_pos hα0 hα1 hβ hp
    exact ⟨lt_of_lt_of_le hw hge, by rw [fn29Indirect, if_neg (not_le.mpr hge), heq]⟩

/-- Global single-valuedness of the Hicksian demand for `p ≫ 0`, `ub > 0`. -/
theorem fn29_hicksianDemand_eq {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) {ub : ℝ} (hub : 0 < ub) :
    hicksianDemand (fn29Utility α β) p ub = {fn29Hicks α β p ub} := by
  have hu0 : fn29Utility α β 0 = 0 := by
    simp [fn29Utility, Real.zero_rpow hα0.ne']
  obtain ⟨hW0, hWv⟩ := fn29Indirect_exp hα0 hα1 hβ hp hub
  have hxU : fn29Demand α β p (fn29Exp α β p ub) ∈
      walrasianDemand (fn29Utility α β) p (fn29Exp α β p ub) := by
    rw [fn29_walrasianDemand_eq hα0 hα1 hβ hp hW0.le]
    rfl
  have hxval : fn29Utility α β (fn29Demand α β p (fn29Exp α β p ub)) = ub := by
    rw [fn29Utility_demand_eq_indirect hα0 hα1 hβ hp hW0.le, hWv]
  have hxE : fn29Hicks α β p ub ∈ hicksianDemand (fn29Utility α β) p ub := by
    unfold fn29Hicks
    rw [← hxval]
    exact (proposition_3_E_1_i (representsOn_utilityPref _ _)
      (fn29Utility_lns hα0 hα1 hβ) hxU).1
  ext y
  rw [Set.mem_singleton_iff]
  constructor
  · intro hy
    have hyE : y ∈ hicksianDemand (fn29Utility α β) p ub := hy
    have hyU := proposition_3_E_1_ii (fn29Utility_continuousOn hα0.le hα1.le) hp
      (by rw [hu0]; exact hub) hyE
    have hyval : fn29Utility α β y = ub :=
      proposition_3_E_3_ii (fn29Utility_continuousOn hα0.le hα1.le) hp
        (by rw [hu0]; exact hub.le) hyE
    have hpy : p ⬝ᵥ y ≤ fn29Exp α β p ub := by
      have h1 := hyE.2 (fn29Hicks α β p ub) hxE.1
      rwa [expenditure_eq_of_mem hxE] at h1
    have hv : fn29Indirect α β p (p ⬝ᵥ y) = ub := by
      rw [← fn29_indirectUtility_eq hα0 hα1 hβ hp (by
        have := fn29Utility_nonneg hα0.le hα1.le hβ.le hyE.1.1
        by_contra h
        push Not at h
        have hy0 : y = 0 := by
          by_contra hy0
          have := exp_dotProduct_pos hp hyE.1.1 hy0
          linarith
        rw [hy0, hu0] at hyval
        linarith)]
      exact hyU.2
    have hpy_eq : p ⬝ᵥ y = fn29Exp α β p ub :=
      (fn29Indirect_strictMonoOn hα0 hα1 hβ hp).injOn
        (by
          have := fn29Utility_nonneg hα0.le hα1.le hβ.le hyE.1.1
          by_contra h
          push Not at h
          have hy0 : y = 0 := by
            by_contra hy0
            have := exp_dotProduct_pos hp hyE.1.1 hy0
            linarith
          rw [hy0, hu0] at hyval
          linarith)
        hW0.le (hv.trans hWv.symm)
    have : y ∈ walrasianDemand (fn29Utility α β) p (fn29Exp α β p ub) := by
      rw [← hpy_eq]
      exact hyU.1
    rw [fn29_walrasianDemand_eq hα0 hα1 hβ hp hW0.le, Set.mem_singleton_iff] at this
    exact this
  · rintro rfl
    exact hxE

/-- Global closed form of the expenditure function for `p ≫ 0`. -/
theorem fn29_expenditure_eq {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) (ub : ℝ) :
    expenditure (fn29Utility α β) p ub = fn29Exp α β p ub := by
  by_cases hub : ub ≤ 0
  · have hzero : (0 : Fin 3 → ℝ) ∈ hicksianDemand (fn29Utility α β) p ub := by
      refine ⟨⟨fun _ => le_rfl, ?_⟩, fun y _ _ => ?_⟩
      · have : fn29Utility α β 0 = 0 := by
          simp [fn29Utility, Real.zero_rpow hα0.ne']
        rw [this]
        exact hub
      · have := fn29Utility_nonneg hα0.le hα1.le hβ.le (show y ∈ nonnegOrthant 3 from by
          assumption)
        positivity
    rw [expenditure_eq_of_mem hzero, fn29Exp, if_pos hub, fn29_dotProduct]
    simp
  · have hub' : 0 < ub := lt_of_not_ge hub
    have hx : fn29Hicks α β p ub ∈ hicksianDemand (fn29Utility α β) p ub := by
      rw [fn29_hicksianDemand_eq hα0 hα1 hβ hp hub']
      rfl
    have hW0 := (fn29Indirect_exp hα0 hα1 hβ hp hub').1
    have hxU : fn29Hicks α β p ub ∈ walrasianDemand (fn29Utility α β) p (fn29Exp α β p ub) := by
      unfold fn29Hicks
      rw [fn29_walrasianDemand_eq hα0 hα1 hβ hp hW0.le]
      rfl
    rw [expenditure_eq_of_mem hx]
    exact proposition_3_D_2_ii (representsOn_utilityPref _ _)
      (fn29Utility_lns hα0 hα1 hβ) hxU

/-- Bridge to the project's Hicksian demand induced by a Walrasian demand selection (3.E.4):
`hicksianOf (fn29Utility α β) (fn29Demand α β) p ub = fn29Hicks α β p ub`. -/
theorem fn29_hicksianOf_eq {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) (ub : ℝ) :
    hicksianOf (fn29Utility α β) (fn29Demand α β) p ub = fn29Hicks α β p ub := by
  rw [hicksianOf, fn29_expenditure_eq hα0 hα1 hβ hp ub, fn29Hicks]

/-- The EMP constraint set is convex on `ℝ³_+`. -/
theorem fn29_convex_empConstraintSet {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (ub : ℝ) : Convex ℝ (empConstraintSet (fn29Utility α β) ub) :=
  fn29Utility_quasiconcaveOn hα0 hα1 hβ ub

/-- Shephard's lemma along a price line for the global closed-form expenditure function. -/
theorem fn29_shephard_line {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {pb : Fin 3 → ℝ} (hpb : StrictlyPositive pb) (l : Fin 3) {ub : ℝ} (hub : 0 < ub)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => expenditure (fn29Utility α β) (priceLine pb l s) ub)
      (fn29Hicks α β (priceLine pb l t) ub l) t := by
  have hpt := priceLine_pos hpb l ht
  have hx : fn29Hicks α β (priceLine pb l t) ub ∈
      hicksianDemand (fn29Utility α β) (priceLine pb l t) ub := by
    rw [fn29_hicksianDemand_eq hα0 hα1 hβ hpt hub]
    rfl
  have huniq : ∀ y ∈ hicksianDemand (fn29Utility α β) (priceLine pb l t) ub,
      y = fn29Hicks α β (priceLine pb l t) ub := by
    rw [fn29_hicksianDemand_eq hα0 hα1 hβ hpt hub]
    intro y hy
    exact Set.mem_singleton_iff.mp hy
  have hdiff := (duality_differentiable_of_unique
    (isClosed_empConstraintSet (fn29Utility_continuousOn hα0.le hα1.le) ub)
    (fn29_convex_empConstraintSet hα0 hα1 hβ ub) hx huniq).2
  have hcomp := hdiff.comp_hasDerivAt t (priceLine_hasDerivAt pb l t)
  rw [dualityDotCLM_apply, dotProduct_single, mul_one] at hcomp
  exact hcomp

/-- Shephard's lemma along a price line stated with the project's `hicksianOf`. -/
theorem fn29_shephard_line_hicksianOf {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {pb : Fin 3 → ℝ} (hpb : StrictlyPositive pb) (l : Fin 3) {ub : ℝ} (hub : 0 < ub)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => expenditure (fn29Utility α β) (priceLine pb l s) ub)
      (hicksianOf (fn29Utility α β) (fn29Demand α β) (priceLine pb l t) ub l) t := by
  rw [fn29_hicksianOf_eq hα0 hα1 hβ (priceLine_pos hpb l ht) ub]
  exact fn29_shephard_line hα0 hα1 hβ hpb l hub ht

/-- At the critical wealth, the two branches of the demand coincide. -/
theorem fn29Demand_corner_eq_interior {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) :
    (![2 * α * fn29CritWealth α β p / ((1 + α) * p 0),
      (1 - α) * fn29CritWealth α β p / ((1 + α) * p 1), 0] : Fin 3 → ℝ) =
      ![α * fn29FullIncome β p (fn29CritWealth α β p) / p 0,
        β ^ 2 * p 2 ^ 2 / p 1 ^ 2,
        (1 - α) * fn29FullIncome β p (fn29CritWealth α β p) / p 2 -
          2 * β ^ 2 * p 2 / p 1] := by
  have h := fn29Demand_interior hα0 hα1 hβ hp (le_of_eq rfl)
  rw [fn29Demand_corner le_rfl] at h
  exact h

/-- Continuity of the closed-form indirect utility in wealth at the critical wealth. -/
theorem fn29Indirect_continuousAt_critWealth {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) {p : Fin 3 → ℝ} (hp : StrictlyPositive p) :
    ContinuousAt (fn29Indirect α β p) (fn29CritWealth α β p) := by
  have hw := fn29CritWealth_pos hα0 hα1 hβ hp
  have heq := fn29IndirectCorner_critWealth hα0 hα1 hβ hp
  have heq' := fn29IndirectInterior_critWealth hα0 hα1 hβ hp
  have hKc := fn29Kc_pos hα0 hα1 hβ
  have hp0 := hp 0
  have hp1 := hp 1
  have hC := fn29Const_pos hα0 hα1 hp
  have hleft : ContinuousAt (fn29IndirectCorner α β p) (fn29CritWealth α β p) := by
    unfold fn29IndirectCorner
    exact (continuousAt_const.mul
      ((continuousAt_id.rpow_const (Or.inl hw.ne')))).div
      continuousAt_const (by positivity)
  have hright : ContinuousAt (fun w => fn29Const α p * fn29FullIncome β p w)
      (fn29CritWealth α β p) := by
    unfold fn29FullIncome
    exact continuousAt_const.mul (continuousAt_id.add continuousAt_const)
  rw [ContinuousAt, fn29Indirect, if_pos le_rfl, heq]
  have h1 : Tendsto (fn29Indirect α β p) (𝓝[≤] (fn29CritWealth α β p))
      (𝓝 (fn29CritUtil α β p)) := by
    apply hleft.tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with w hw'
    rw [fn29Indirect, if_pos hw']
  have h2 : Tendsto (fn29Indirect α β p) (𝓝[>] (fn29CritWealth α β p))
      (𝓝 (fn29CritUtil α β p)) := by
    apply hright.tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with w hw'
    rw [fn29Indirect, if_neg (not_le.mpr hw'), heq']
  rw [← nhdsLE_sup_nhdsGT _, tendsto_sup]
  exact ⟨h1, h2⟩

/-- `C¹` gluing of the closed-form indirect utility in wealth at the critical wealth. -/
theorem fn29Indirect_hasDerivAt_critWealth {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) {p : Fin 3 → ℝ} (hp : StrictlyPositive p) :
    HasDerivAt (fn29Indirect α β p) (fn29Const α p) (fn29CritWealth α β p) := by
  have hw := fn29CritWealth_pos hα0 hα1 hβ hp
  have h2 : 0 < 1 + α := by linarith
  have hKc := fn29Kc_pos hα0 hα1 hβ
  have hp0 := hp 0
  have hp1 := hp 1
  have hC := fn29Const_pos hα0 hα1 hp
  have heq := fn29IndirectCorner_critWealth hα0 hα1 hβ hp
  have heq' := fn29IndirectInterior_critWealth hα0 hα1 hβ hp
  have hleft : HasDerivAt (fn29IndirectCorner α β p)
      (fn29Const α p) (fn29CritWealth α β p) := by
    unfold fn29IndirectCorner
    have h := ((hasDerivAt_id' (fn29CritWealth α β p)).rpow_const
      (p := (1 + α) / 2) (Or.inl hw.ne')).const_mul
      (2 * α ^ α * β ^ (1 - α) * (1 - α) ^ ((1 - α) / 2) / (1 + α) ^ ((1 + α) / 2)) |>.div_const
      (p 0 ^ α * p 1 ^ ((1 - α) / 2))
    convert h using 1
    · rfl
    rw [← heq, fn29IndirectCorner]
    have hpow : (fn29CritWealth α β p) ^ ((1 + α) / 2 - 1) =
        (fn29CritWealth α β p) ^ ((1 + α) / 2) / fn29CritWealth α β p := by
      rw [Real.rpow_sub hw, Real.rpow_one]
    rw [hpow]
    field_simp
    ring
  have hright : HasDerivAt (fun w => fn29Const α p * fn29FullIncome β p w)
      (fn29Const α p) (fn29CritWealth α β p) := by
    unfold fn29FullIncome
    exact ((hasDerivAt_id' (fn29CritWealth α β p)).add_const _).const_mul _
  rw [hasDerivAt_iff_tendsto_slope]
  have h1 : Tendsto (slope (fn29Indirect α β p) (fn29CritWealth α β p))
      (𝓝[≤] (fn29CritWealth α β p)) (𝓝 (fn29Const α p)) := by
    apply (hasDerivAt_iff_tendsto_slope.mp hleft).congr'
    filter_upwards [self_mem_nhdsWithin] with w hw'
    unfold slope
    rw [fn29Indirect, if_pos hw', fn29Indirect, if_pos le_rfl, heq]
  have h2 : Tendsto (slope (fn29Indirect α β p) (fn29CritWealth α β p))
      (𝓝[>] (fn29CritWealth α β p)) (𝓝 (fn29Const α p)) := by
    apply (hasDerivAt_iff_tendsto_slope.mp hright).congr'
    filter_upwards [self_mem_nhdsWithin] with w hw'
    unfold slope
    rw [fn29Indirect, if_neg (not_le.mpr hw'), fn29Indirect, if_pos le_rfl, heq, heq']
  rw [← nhdsLE_sup_nhdsGT _, tendsto_sup]
  exact ⟨h1, h2⟩

/-! ## The explicit rational witness and equal-revenue taxes -/

end MWG.ClassicalDemand

