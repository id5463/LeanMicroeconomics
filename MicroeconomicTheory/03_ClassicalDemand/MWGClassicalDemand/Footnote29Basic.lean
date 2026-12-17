/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import MWGClassicalDemand.LastWelfare
import MWGClassicalDemand.CloserSqrtUtility
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Footnote 29: the area variation can misrank equal-revenue taxes for small taxes

MWG, Section 3.I, p. 90, footnote 29. We construct an explicit three-good example on the whole
nonnegative orthant `ℝ³_+` and prove that the area-variation deadweight loss strictly reverses
the welfare ranking of two equal-revenue taxes for all sufficiently small revenues `T > 0`.

* Utility `u(x) = x₁^α (x₃ + 2β √x₂)^(1-α)` (`fn29Utility`), `α ∈ (0, 1)`, `β > 0`. It is
  continuous, monotone, locally nonsatiated and quasiconcave on `ℝ³_+`, and strictly quasiconcave
  on the positive-utility set `{x ∈ ℝ³_+ | 0 < u x}` (as for Cobb-Douglas, zero-utility faces
  preclude strict quasiconcavity on the whole closed orthant).
* Global piecewise Walrasian demand (`fn29Demand`), indirect utility (`fn29Indirect`), Hicksian
  demand (`fn29Hicks`) and expenditure (`fn29Exp`), with the corner `x₃ = 0` below the critical
  wealth `w*(p) = (1+α)/(1-α) · β²p₃²/p₂` and the interior regime above it. Both regimes agree
  at the boundary, and the indirect utility is `C¹` in wealth there.
* Explicit rational witness `α = 1/10`, `β = 1`, `p⁰ = (1, 1, 1)`, initial wealth `w = 15/4`
  (full income `W = w + 1 = 19/4`). Tax 1 on good 1 at rate `t(T) = 40T/(19 - 40T)` and tax 2 on
  good 2 (small-tax branch) at rate `s(T) = 2T/(1 - 2T + √(1 - 4T))` raise the same revenue `T`.
* Second-order expansions in `T`: both book deadweight losses (3.I.5) and (3.I.6) satisfy
  `DWL₁(T) = (18/19)T² + o(T²) < T² + o(T²) = DWL₂(T)`, whereas the area-variation deadweight
  losses satisfy `DWL_AV,₁(T) = (20/19)T² + o(T²) > T² + o(T²) = DWL_AV,₂(T)`.
-/

namespace MWG.ClassicalDemand

open MWG.ConsumerChoice Kreps.PreferenceProperties Filter Topology Asymptotics

/-- Full income `W(p, w) = w + β² p₃² / p₂`. -/
noncomputable def fn29FullIncome (β : ℝ) (p : Fin 3 → ℝ) (w : ℝ) : ℝ :=
  w + β ^ 2 * p 2 ^ 2 / p 1

/-- Cobb-Douglas price constant `C(p₁, p₃) = (α/p₁)^α ((1-α)/p₃)^(1-α)`. -/
noncomputable def fn29Const (α : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  (α / p 0) ^ α * ((1 - α) / p 2) ^ (1 - α)

/-- Candidate utility `u(x) = x₁^α (x₃ + 2β √x₂)^(1-α)`. -/
noncomputable def fn29Utility (α β : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  x 0 ^ α * (x 2 + 2 * β * Real.sqrt (x 1)) ^ (1 - α)

/-- Critical wealth `w*(p) = (1+α)/(1-α) · β²p₃²/p₂` separating the corner `x₃ = 0` from the
interior regime. -/
noncomputable def fn29CritWealth (α β : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  (1 + α) / (1 - α) * (β ^ 2 * p 2 ^ 2 / p 1)

/-- Global Walrasian demand on `ℝ³_+` (for `p ≫ 0`, `w ≥ 0`). At `w = 0` the corner branch is
`0`; at `w = w*(p)` both branches coincide. -/
noncomputable def fn29Demand (α β : ℝ) (p : Fin 3 → ℝ) (w : ℝ) : Fin 3 → ℝ :=
  if w ≤ fn29CritWealth α β p then
    ![2 * α * w / ((1 + α) * p 0), (1 - α) * w / ((1 + α) * p 1), 0]
  else
    ![α * fn29FullIncome β p w / p 0, β ^ 2 * p 2 ^ 2 / p 1 ^ 2,
      (1 - α) * fn29FullIncome β p w / p 2 - 2 * β ^ 2 * p 2 / p 1]

/-- Corner indirect utility `K_c w^((1+α)/2) / (p₁^α p₂^((1-α)/2))`. -/
noncomputable def fn29IndirectCorner (α β : ℝ) (p : Fin 3 → ℝ) (w : ℝ) : ℝ :=
  (2 * α ^ α * β ^ (1 - α) * (1 - α) ^ ((1 - α) / 2) / (1 + α) ^ ((1 + α) / 2)) *
    w ^ ((1 + α) / 2) / (p 0 ^ α * p 1 ^ ((1 - α) / 2))

/-- Global indirect utility on `ℝ³_+`. -/
noncomputable def fn29Indirect (α β : ℝ) (p : Fin 3 → ℝ) (w : ℝ) : ℝ :=
  if w ≤ fn29CritWealth α β p then fn29IndirectCorner α β p w
  else fn29Const α p * fn29FullIncome β p w

/-- Critical utility `ū*(p) = v(p, w*(p))`. -/
noncomputable def fn29CritUtil (α β : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  2 * β ^ 2 * p 2 ^ 2 / ((1 - α) * p 1) * fn29Const α p

/-- Global expenditure function on `ℝ³_+` (for `p ≫ 0`). -/
noncomputable def fn29Exp (α β : ℝ) (p : Fin 3 → ℝ) (ub : ℝ) : ℝ :=
  if ub ≤ 0 then 0
  else if ub ≤ fn29CritUtil α β p then
    (ub * p 0 ^ α * p 1 ^ ((1 - α) / 2) /
      (2 * α ^ α * β ^ (1 - α) * (1 - α) ^ ((1 - α) / 2) / (1 + α) ^ ((1 + α) / 2))) ^
      (2 / (1 + α))
  else ub / fn29Const α p - β ^ 2 * p 2 ^ 2 / p 1

/-- Global Hicksian demand on `ℝ³_+` (for `p ≫ 0`). -/
noncomputable def fn29Hicks (α β : ℝ) (p : Fin 3 → ℝ) (ub : ℝ) : Fin 3 → ℝ :=
  fn29Demand α β p (fn29Exp α β p ub)

/-- `C(p₁, p₃) > 0` for `α ∈ (0, 1)` and `p ≫ 0`. -/
theorem fn29Const_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {p : Fin 3 → ℝ}
    (hp : StrictlyPositive p) : 0 < fn29Const α p := by
  have h1 : 0 < 1 - α := by linarith
  exact mul_pos (Real.rpow_pos_of_pos (div_pos hα0 (hp 0)) _)
    (Real.rpow_pos_of_pos (div_pos h1 (hp 2)) _)

/-- The constant `K_c` is positive. -/
theorem fn29Kc_pos {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    0 < 2 * α ^ α * β ^ (1 - α) * (1 - α) ^ ((1 - α) / 2) / (1 + α) ^ ((1 + α) / 2) := by
  have h1 : 0 < 1 - α := by linarith
  have h2 : 0 < 1 + α := by linarith
  positivity

/-- `w*(p) > 0` for `α ∈ (0, 1)`, `β > 0`, `p ≫ 0`. -/
theorem fn29CritWealth_pos {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) : 0 < fn29CritWealth α β p := by
  have h1 : 0 < 1 - α := by linarith
  have h2 : 0 < 1 + α := by linarith
  have h0 := hp 0
  have h1' := hp 1
  have h2' := hp 2
  unfold fn29CritWealth
  positivity

/-- `ū*(p) > 0` for `α ∈ (0, 1)`, `β > 0`, `p ≫ 0`. -/
theorem fn29CritUtil_pos {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) : 0 < fn29CritUtil α β p := by
  have h1 : 0 < 1 - α := by linarith
  have hC := fn29Const_pos hα0 hα1 hp
  have h1' := hp 1
  have h2' := hp 2
  unfold fn29CritUtil
  positivity

/-- The utility is nonnegative on `ℝ³_+`. -/
theorem fn29Utility_nonneg {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ : 0 ≤ β)
    {x : Fin 3 → ℝ} (hx : x ∈ nonnegOrthant 3) : 0 ≤ fn29Utility α β x := by
  have h0 : 0 ≤ x 0 := hx 0
  have h1 : 0 ≤ x 1 := hx 1
  have h2 : 0 ≤ x 2 := hx 2
  have hs : 0 ≤ Real.sqrt (x 1) := Real.sqrt_nonneg _
  have hy : 0 ≤ x 2 + 2 * β * Real.sqrt (x 1) := by positivity
  exact mul_nonneg (Real.rpow_nonneg h0 _) (Real.rpow_nonneg hy _)

/-- The utility is continuous on all of `ℝ³` for `0 ≤ α ≤ 1`. -/
theorem fn29Utility_continuous {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    Continuous (fn29Utility α β) := by
  have h1 : 0 ≤ 1 - α := by linarith
  exact ((Real.continuous_rpow_const hα0).comp (continuous_apply 0)).mul
    ((Real.continuous_rpow_const h1).comp
      ((continuous_apply 2).add (continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_apply 1)))))

/-- The utility is continuous on `ℝ³_+`. -/
theorem fn29Utility_continuousOn {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ContinuousOn (fn29Utility α β) (nonnegOrthant 3) :=
  (fn29Utility_continuous hα0 hα1).continuousOn

/-- The utility is weakly monotone on `ℝ³_+`. -/
theorem fn29Utility_monotone {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    PrefMonotone (nonnegOrthant 3) (utilityPref (fn29Utility α β)) := by
  intro x hx y hy hxy
  have h1 : 0 < 1 - α := by linarith
  have hx0 : 0 ≤ x 0 := hx 0
  have hx1 : 0 ≤ x 1 := hx 1
  have hx2 : 0 ≤ x 2 := hx 2
  have hy0 : 0 ≤ y 0 := hy 0
  have hy1 : 0 ≤ y 1 := hy 1
  have hy2 : 0 ≤ y 2 := hy 2
  have hs : Real.sqrt (x 1) ≤ Real.sqrt (y 1) := Real.sqrt_le_sqrt (hxy 1).le
  have hA : x 0 ^ α < y 0 ^ α := Real.rpow_lt_rpow hx0 (hxy 0) hα0
  have hB : x 2 + 2 * β * Real.sqrt (x 1) ≤ y 2 + 2 * β * Real.sqrt (y 1) := by
    have := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * β by positivity)
    linarith [hxy 2]
  have hC : (x 2 + 2 * β * Real.sqrt (x 1)) ^ (1 - α) ≤
      (y 2 + 2 * β * Real.sqrt (y 1)) ^ (1 - α) :=
    Real.rpow_le_rpow (by positivity) hB h1.le
  have hD : 0 < (x 2 + 2 * β * Real.sqrt (x 1)) ^ (1 - α) :=
    Real.rpow_pos_of_pos (by positivity) _
  exact mul_lt_mul hA hC hD (Real.rpow_nonneg (by positivity) _)

/-- The utility preference is locally nonsatiated on `ℝ³_+`. -/
theorem fn29Utility_lns {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    LocallyNonsatiated (nonnegOrthant 3) (utilityPref (fn29Utility α β)) := by
  intro x hx ε hε
  set c := ε / 4 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨x + fun _ => c, fun l => add_nonneg (hx l) hc0.le, ?_, ?_⟩
  · rw [euclidDist_add_const, abs_of_pos hc0]
    have hsqrt : Real.sqrt 3 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hcast : Real.sqrt ((3 : ℕ) : ℝ) * c ≤ 2 * c :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hsqrt) hc0.le
    simp only [c] at hcast ⊢
    linarith
  · have hlt : fn29Utility α β x < fn29Utility α β (x + fun _ => c) := by
      have hx0 := hx 0
      have hx1 := hx 1
      have hx2 := hx 2
      have hs : 0 ≤ Real.sqrt (x 1) := Real.sqrt_nonneg _
      have hs' : Real.sqrt (x 1) ≤ Real.sqrt (x 1 + c) :=
        Real.sqrt_le_sqrt (by linarith)
      have h1 : 0 < 1 - α := by linarith
      rcases hx0.lt_or_eq with hpos | hzero
      · have hA : x 0 ^ α < (x 0 + c) ^ α := Real.rpow_lt_rpow hx0 (by linarith) hα0
        have hB : (x 2 + 2 * β * Real.sqrt (x 1)) ^ (1 - α) ≤
            (x 2 + c + 2 * β * Real.sqrt (x 1 + c)) ^ (1 - α) := by
          apply Real.rpow_le_rpow (by positivity) _ h1.le
          nlinarith
        have hC : 0 < (x 2 + 2 * β * Real.sqrt (x 1)) ^ (1 - α) :=
          Real.rpow_pos_of_pos (by positivity) _
        simp only [fn29Utility, Pi.add_apply]
        exact mul_lt_mul hA hB hC (Real.rpow_nonneg (by positivity) _)
      · have hzero' : x 0 = 0 := hzero.symm
        simp only [fn29Utility, Pi.add_apply, hzero', zero_add, Real.zero_rpow hα0.ne', zero_mul]
        exact mul_pos (Real.rpow_pos_of_pos hc0 _) (Real.rpow_pos_of_pos (by positivity) _)
    exact ⟨hlt.le, not_le.mpr hlt⟩

/-- The square-root map is concave on `[0, ∞)`. -/
theorem fn29_sqrt_concave {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) :
    θ * Real.sqrt a + (1 - θ) * Real.sqrt b ≤
      Real.sqrt (θ * a + (1 - θ) * b) := by
  have h1 : 0 ≤ 1 - θ := by linarith
  have hsq : (θ * Real.sqrt a + (1 - θ) * Real.sqrt b) ^ 2 ≤
      θ * a + (1 - θ) * b := by
    have hsa := Real.sq_sqrt ha
    have hsb := Real.sq_sqrt hb
    have hθa : 0 ≤ θ * (1 - θ) := mul_nonneg hθ0 h1
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b),
      mul_nonneg hθa (sq_nonneg (Real.sqrt a - Real.sqrt b))]
  have hnn : 0 ≤ θ * Real.sqrt a + (1 - θ) * Real.sqrt b := by positivity
  nlinarith [Real.sq_sqrt (show 0 ≤ θ * a + (1 - θ) * b by positivity),
    Real.sqrt_nonneg (θ * a + (1 - θ) * b)]

/-- Strict concavity of the square-root map on `[0, ∞)` for distinct points. -/
theorem fn29_sqrt_strictConcave {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    θ * Real.sqrt a + (1 - θ) * Real.sqrt b <
      Real.sqrt (θ * a + (1 - θ) * b) := by
  have h1 : 0 < 1 - θ := by linarith
  have hsq : (θ * Real.sqrt a + (1 - θ) * Real.sqrt b) ^ 2 <
      θ * a + (1 - θ) * b := by
    have hsa := Real.sq_sqrt ha
    have hsb := Real.sq_sqrt hb
    have hne : Real.sqrt a ≠ Real.sqrt b := fun h =>
      hab (by nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b])
    have hθa : 0 < θ * (1 - θ) := mul_pos hθ0 h1
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  have hnn : 0 ≤ θ * Real.sqrt a + (1 - θ) * Real.sqrt b := by
    have := Real.sqrt_nonneg a
    have := Real.sqrt_nonneg b
    positivity
  nlinarith [Real.sq_sqrt (show 0 ≤ θ * a + (1 - θ) * b by positivity),
    Real.sqrt_nonneg (θ * a + (1 - θ) * b)]

/-- Auxiliary facts for a bundle in the positive-utility set. -/
theorem fn29_pos_parts {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {β : ℝ} {x : Fin 3 → ℝ}
    (hx : x ∈ nonnegOrthant 3) (hu : 0 < fn29Utility α β x) :
    0 < x 0 ∧ 0 < x 2 + 2 * β * Real.sqrt (x 1) := by
  have h1 : 0 < 1 - α := by linarith
  constructor
  · by_contra h
    push Not at h
    have hx0 : x 0 = 0 := le_antisymm h (hx 0)
    simp [fn29Utility, hx0, Real.zero_rpow hα0.ne'] at hu
  · by_contra h
    push Not at h
    have hxg : x 2 + 2 * β * Real.sqrt (x 1) = 0 := le_antisymm h (by positivity)
    simp [fn29Utility, hxg, Real.zero_rpow h1.ne'] at hu

/-- On the positive-utility set, the utility is strictly quasiconcave. -/
theorem fn29Utility_strictlyQuasiconcaveOn_pos {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) :
    StrictlyQuasiconcaveOn {x ∈ nonnegOrthant 3 | 0 < fn29Utility α β x}
      (fn29Utility α β) := by
  have h1 : 0 < 1 - α := by linarith
  constructor
  · intro x hx y hy a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    obtain ⟨hx0, hxg⟩ := fn29_pos_parts hα0 hα1 hx.1 hx.2
    obtain ⟨hy0, hyg⟩ := fn29_pos_parts hα0 hα1 hy.1 hy.2
    have hsc := fn29_sqrt_concave (hx.1 1) (hy.1 1) ha (by linarith)
    refine ⟨?_, ?_⟩
    · intro l
      fin_cases l <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      · exact add_nonneg (mul_nonneg ha (hx.1 0)) (mul_nonneg (by linarith) (hy.1 0))
      · exact add_nonneg (mul_nonneg ha (hx.1 1)) (mul_nonneg (by linarith) (hy.1 1))
      · exact add_nonneg (mul_nonneg ha (hx.1 2)) (mul_nonneg (by linarith) (hy.1 2))
    · have hg : 0 < (a • x + (1 - a) • y) 2 + 2 * β * Real.sqrt ((a • x + (1 - a) • y) 1) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith
      have h0 : 0 < (a • x + (1 - a) • y) 0 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        positivity
      exact mul_pos (Real.rpow_pos_of_pos h0 _) (Real.rpow_pos_of_pos hg _)
  · intro x hx y hy hxy θ hθ0 hθ1 t htx hty
    obtain ⟨hx0, hxg⟩ := fn29_pos_parts hα0 hα1 hx.1 hx.2
    obtain ⟨hy0, hyg⟩ := fn29_pos_parts hα0 hα1 hy.1 hy.2
    have hθ1' : 0 < 1 - θ := by linarith
    set z := θ • x + (1 - θ) • y with hz
    have hz0 : 0 < z 0 := by
      simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      positivity
    have hsc := fn29_sqrt_concave (hx.1 1) (hy.1 1) hθ0.le hθ1.le
    have hzg : θ * (x 2 + 2 * β * Real.sqrt (x 1)) +
        (1 - θ) * (y 2 + 2 * β * Real.sqrt (y 1)) ≤
        z 2 + 2 * β * Real.sqrt (z 1) := by
      simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
    have hzg0 : 0 < z 2 + 2 * β * Real.sqrt (z 1) := by
      have : 0 < θ * (x 2 + 2 * β * Real.sqrt (x 1)) +
          (1 - θ) * (y 2 + 2 * β * Real.sqrt (y 1)) := by positivity
      linarith
    have hzpos : 0 < fn29Utility α β z :=
      mul_pos (Real.rpow_pos_of_pos hz0 _) (Real.rpow_pos_of_pos hzg0 _)
    rcases le_total t 0 with ht | ht0
    · exact ht.trans_lt hzpos
    · by_cases hpair : x 0 = y 0 ∧ x 2 + 2 * β * Real.sqrt (x 1) =
          y 2 + 2 * β * Real.sqrt (y 1)
      · -- Same `(x₁, x₃ + 2β√x₂)` but `x ≠ y` forces `x₂ ≠ y₂`; strict √ concavity applies.
        have h1ne : x 1 ≠ y 1 := by
          intro h1eq
          apply hxy
          funext l
          fin_cases l
          · simpa using hpair.1
          · simpa using h1eq
          · have h := hpair.2
            rw [h1eq] at h
            simpa using sub_eq_zero.mp (by linarith : x 2 - y 2 = 0)
        have hstrict := fn29_sqrt_strictConcave (hx.1 1) (hy.1 1) h1ne hθ0 hθ1
        have hz0' : z 0 = x 0 := by
          simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hpair.1]
          ring
        have hzg' : z 2 + 2 * β * Real.sqrt (z 1) >
            x 2 + 2 * β * Real.sqrt (x 1) := by
          simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          nlinarith [hpair.2]
        have hux : t ≤ x 0 ^ α * (x 2 + 2 * β * Real.sqrt (x 1)) ^ (1 - α) := htx
        have hpow : (x 2 + 2 * β * Real.sqrt (x 1)) ^ (1 - α) <
            (z 2 + 2 * β * Real.sqrt (z 1)) ^ (1 - α) :=
          Real.rpow_lt_rpow (by positivity) hzg' h1
        have hmul := mul_lt_mul_of_pos_left hpow (Real.rpow_pos_of_pos hx0 α)
        unfold fn29Utility
        rw [hz0']
        linarith
      · -- Distinct `(x₁, x₃ + 2β√x₂)`: strict quasiconcavity of Cobb-Douglas via `log`.
        have hlogx : Real.log t ≤ α * Real.log (x 0) +
            (1 - α) * Real.log (x 2 + 2 * β * Real.sqrt (x 1)) := by
          have hux : t ≤ x 0 ^ α * (x 2 + 2 * β * Real.sqrt (x 1)) ^ (1 - α) := htx
          have hlog := (Real.log_le_log_iff ht0 (by positivity)).2 hux
          rwa [Real.log_mul (Real.rpow_pos_of_pos hx0 _).ne'
            (Real.rpow_pos_of_pos hxg _).ne', Real.log_rpow hx0, Real.log_rpow hxg] at hlog
        have hlogy : Real.log t ≤ α * Real.log (y 0) +
            (1 - α) * Real.log (y 2 + 2 * β * Real.sqrt (y 1)) := by
          have huy : t ≤ y 0 ^ α * (y 2 + 2 * β * Real.sqrt (y 1)) ^ (1 - α) := hty
          have hlog := (Real.log_le_log_iff ht0 (by positivity)).2 huy
          rwa [Real.log_mul (Real.rpow_pos_of_pos hy0 _).ne'
            (Real.rpow_pos_of_pos hyg _).ne', Real.log_rpow hy0, Real.log_rpow hyg] at hlog
        have hma : 0 < θ * x 0 + (1 - θ) * y 0 := by positivity
        have hmb : 0 < θ * (x 2 + 2 * β * Real.sqrt (x 1)) +
            (1 - θ) * (y 2 + 2 * β * Real.sqrt (y 1)) := by positivity
        have hlogz : α * Real.log (θ * x 0 + (1 - θ) * y 0) +
            (1 - α) * Real.log (θ * (x 2 + 2 * β * Real.sqrt (x 1)) +
              (1 - θ) * (y 2 + 2 * β * Real.sqrt (y 1))) > Real.log t := by
          by_cases h0ne : x 0 = y 0
          · have hgne : x 2 + 2 * β * Real.sqrt (x 1) ≠
                y 2 + 2 * β * Real.sqrt (y 1) := fun h => hpair ⟨h0ne, h⟩
            have h1 := strictConcaveOn_log_Ioi.2 hxg hyg hgne hθ0 hθ1' (by ring)
            simp only [smul_eq_mul] at h1
            rw [h0ne] at *
            have h2 : θ * y 0 + (1 - θ) * y 0 = y 0 := by ring
            rw [h2] at *
            nlinarith
          · have h1 := strictConcaveOn_log_Ioi.2 hx0 hy0 h0ne hθ0 hθ1' (by ring)
            have h2 := strictConcaveOn_log_Ioi.concaveOn.2 hxg hyg hθ0.le hθ1'.le
              (by ring)
            simp only [smul_eq_mul] at h1 h2
            nlinarith
        have hlogz' : Real.log t < Real.log (z 0 ^ α *
            (z 2 + 2 * β * Real.sqrt (z 1)) ^ (1 - α)) := by
          rw [Real.log_mul (Real.rpow_pos_of_pos hz0 _).ne'
            (Real.rpow_pos_of_pos hzg0 _).ne', Real.log_rpow hz0, Real.log_rpow hzg0]
          have h0le : θ * x 0 + (1 - θ) * y 0 ≤ z 0 := by
            simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
          have h0log := (Real.log_le_log_iff hma hz0).2 h0le
          have hglog := (Real.log_le_log_iff hmb hzg0).2 hzg
          nlinarith
        exact (Real.log_lt_log_iff ht0 hzpos).mp hlogz'

/-- The utility is quasiconcave on the whole `ℝ³_+`. -/
theorem fn29Utility_quasiconcaveOn {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    QuasiconcaveOn ℝ (nonnegOrthant 3) (fn29Utility α β) := by
  intro r
  rcases le_total r 0 with hr | hr
  · have hset : {x ∈ nonnegOrthant 3 | r ≤ fn29Utility α β x} = nonnegOrthant 3 := by
      ext x
      simp only [Set.mem_setOf_eq]
      exact ⟨fun h => h.1, fun h => ⟨h, hr.trans (fn29Utility_nonneg hα0.le hα1.le hβ.le h)⟩⟩
    rw [hset]
    exact convex_nonnegOrthant 3
  · rcases hr.lt_or_eq with hrpos | hrzero
    · have hconv := (fn29Utility_strictlyQuasiconcaveOn_pos hα0 hα1 hβ).1
      intro x hx y hy a b ha hb hab
      have hx' : x ∈ {x ∈ nonnegOrthant 3 | 0 < fn29Utility α β x} :=
        ⟨hx.1, lt_of_lt_of_le hrpos hx.2⟩
      have hy' : y ∈ {x ∈ nonnegOrthant 3 | 0 < fn29Utility α β x} :=
        ⟨hy.1, lt_of_lt_of_le hrpos hy.2⟩
      exact ⟨(convex_nonnegOrthant 3) hx.1 hy.1 ha hb hab,
        (hconv hx' hy' ha hb hab).2⟩
    · subst r
      have hset : {x ∈ nonnegOrthant 3 | (0 : ℝ) ≤ fn29Utility α β x} = nonnegOrthant 3 := by
        ext x
        simp only [Set.mem_setOf_eq]
        exact ⟨fun h => h.1, fun h =>
          ⟨h, fn29Utility_nonneg hα0.le hα1.le hβ.le h⟩⟩
      rw [hset]
      exact convex_nonnegOrthant 3

/-- The preference represented by `fn29Utility` is convex on `ℝ³_+`. -/
theorem fn29_prefConvex {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    PrefConvex (nonnegOrthant 3) (utilityPref (fn29Utility α β)) :=
  (prefConvex_iff_quasiconcaveOn (convex_nonnegOrthant 3)
    (representsOn_utilityPref _ _)).mpr (fn29Utility_quasiconcaveOn hα0 hα1 hβ)

/-! ## Global UMP: feasibility, optimality, uniqueness and indirect utility -/

/-- Dot product in `Fin 3`. -/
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
    fin_cases l
    · simp only [fn29_vec3_zero, fn29FullIncome, fn29CritWealth] at *
      field_simp
      ring
    · simp only [fn29_vec3_one, fn29FullIncome, fn29CritWealth] at *
      field_simp
      ring
    · simp only [fn29_vec3_two, fn29FullIncome, fn29CritWealth] at *
      field_simp
      ring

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
    constructor
    · refine ⟨fun l => ?_, ?_⟩
      · fin_cases l <;> simp only [fn29_vec3_zero, fn29_vec3_one, fn29_vec3_two] <;> positivity
      · rw [fn29_dotProduct]
        simp only [fn29_vec3_zero, fn29_vec3_one, fn29_vec3_two]
        field_simp
        ring_nf
        exact le_rfl
    · rw [fn29_dotProduct]
      simp only [fn29_vec3_zero, fn29_vec3_one, fn29_vec3_two]
      field_simp
      ring
  · rw [fn29Demand_interior hα0 hα1 hβ hp (le_of_not_ge hc)]
    have hw' : (1 + α) / (1 - α) * (β ^ 2 * p 2 ^ 2 / p 1) ≤ w := le_of_not_ge hc
    have hx2 : 0 ≤ (1 - α) * fn29FullIncome β p w / p 2 - 2 * β ^ 2 * p 2 / p 1 := by
      rw [sub_nonneg, div_le_div_iff₀ hp1 hp2]
      unfold fn29FullIncome
      have hβ2 : 0 ≤ β ^ 2 * p 2 ^ 2 / p 1 := by positivity
      have hmul := mul_le_mul_of_nonneg_right hw' (show 0 ≤ p 1 * p 2 by positivity)
      field_simp at hmul ⊢
      nlinarith
    constructor
    · refine ⟨fun l => ?_, ?_⟩
      · fin_cases l
        · simp only [fn29_vec3_zero]
          exact div_nonneg (mul_nonneg hα0.le (by unfold fn29FullIncome; positivity)) hp0.le
        · simp only [fn29_vec3_one]
          positivity
        · simp only [fn29_vec3_two]
          exact hx2
      · rw [fn29_dotProduct]
        simp only [fn29_vec3_zero, fn29_vec3_one, fn29_vec3_two]
        field_simp
        unfold fn29FullIncome
        ring_nf
        exact le_rfl
    · rw [fn29_dotProduct]
      simp only [fn29_vec3_zero, fn29_vec3_one, fn29_vec3_two, fn29FullIncome]
      field_simp
      ring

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
    refine ⟨by positivity, by positivity, ?_⟩
    have : 0 < Real.sqrt ((1 - α) * w / ((1 + α) * p 1)) := Real.sqrt_pos.2 (by positivity)
    positivity
  · rw [fn29Demand_interior hα0 hα1 hβ hp (le_of_not_ge hc)]
    have hw' : (1 + α) / (1 - α) * (β ^ 2 * p 2 ^ 2 / p 1) ≤ w := le_of_not_ge hc
    have hW : 0 < fn29FullIncome β p w := by
      unfold fn29FullIncome
      positivity
    have hx2 : 0 < (1 - α) * fn29FullIncome β p w / p 2 - 2 * β ^ 2 * p 2 / p 1 := by
      rcases hw'.lt_or_eq with hlt | heq
      · rw [sub_pos, div_lt_div_iff₀ hp1 hp2]
        unfold fn29FullIncome
        have hmul := mul_lt_mul_of_pos_right hlt (show 0 < p 1 * p 2 by positivity)
        field_simp at hmul ⊢
        nlinarith
      · have heq' := heq
        unfold fn29CritWealth at heq'
        have : (1 - α) * fn29FullIncome β p w / p 2 = 2 * β ^ 2 * p 2 / p 1 := by
          unfold fn29FullIncome
          field_simp at heq' ⊢
          nlinarith
        linarith
    simp only [fn29_vec3_zero, fn29_vec3_one, fn29_vec3_two]
    refine ⟨by positivity, by positivity, ?_⟩
    have hs : 0 < Real.sqrt (β ^ 2 * p 2 ^ 2 / p 1 ^ 2) := Real.sqrt_pos.2 (by positivity)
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
  · rw [if_pos hc, fn29Demand_corner hc]
  · rw [if_neg hc, fn29Demand_interior hα0 hα1 hβ hp (le_of_not_ge hc)]
    simp only [fn29_vec3_one]
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    field_simp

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
  have hty : 0 < fn29Utility α β y := by
    exact mul_pos (Real.rpow_pos_of_pos hy0 _) (Real.rpow_pos_of_pos hyg _)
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
    field_simp
    ring
  rw [hlogx, hlogy, e0]
  have hmul0 := mul_le_mul_of_nonneg_left h0 hα0.le
  have hmulg := mul_le_mul_of_nonneg_left (hg.trans (by linarith [htan'])) h1.le
  nlinarith [eg]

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
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hsq : s ^ 2 = (1 - α) * w / ((1 + α) * p 1) := Real.sq_sqrt (by positivity)
  rw [div_le_div_iff₀ (by positivity : 0 < 2 * β * s) (by positivity : 0 < 2 * w)]
  have hstep : (1 - α) * w ≤ (1 + α) * β * p 2 * s := by
    rw [← sq_le_sq₀ (by positivity) (by positivity)]
    have hsq' : ((1 + α) * β * p 2 * s) ^ 2 =
        (1 + α) ^ 2 * β ^ 2 * p 2 ^ 2 * ((1 - α) * w / ((1 + α) * p 1)) := by
      rw [mul_pow, hsq]
      ring
    rw [hsq']
    have hws : w ≤ (1 + α) / (1 - α) * (β ^ 2 * p 2 ^ 2 / p 1) := hc
    have hcancel : (1 + α) ^ 2 * β ^ 2 * p 2 ^ 2 * ((1 - α) * w / ((1 + α) * p 1)) =
        ((1 + α) * (1 - α) * β ^ 2 * p 2 ^ 2 / p 1) * w := by
      field_simp
      ring
    rw [hcancel]
    have hmul := mul_le_mul_of_nonneg_right hws (show 0 ≤ (1 - α) * p 1 by positivity)
    field_simp at hmul ⊢
    nlinarith
  nlinarith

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
          lt_of_le_of_ne (by positivity) (Ne.symm hyg)
        have htan := fn29_log_sub_log_le hα0 hα1 hβ hp hw0 hy.1 hy0' hyg'
        have hpy : p 0 * y 0 + p 1 * y 1 + p 2 * y 2 ≤ w := by
          simpa [fn29_dotProduct] using hy.2
        by_cases hc : w ≤ fn29CritWealth α β p
        · -- Corner regime: multiply the tangent inequality by `2w > 0` to clear denominators.
          rw [fn29Demand_corner hc] at htan
          simp only [fn29_vec3_zero, fn29_vec3_one, fn29_vec3_two, add_zero] at htan
          have hc2 := fn29_corner_coeff_le hα0 hα1 hβ hp hw0 hc
          have hsq : Real.sqrt ((1 - α) * w / ((1 + α) * p 1)) ^ 2 =
              (1 - α) * w / ((1 + α) * p 1) := Real.sq_sqrt (by positivity)
          have hc0 : α / (2 * α * w / ((1 + α) * p 0)) * (y 0 - 2 * α * w / ((1 + α) * p 0)) =
              (1 + α) * p 0 / (2 * w) * y 0 - (1 + α) / 2 := by
            field_simp
            ring
          have hc1 : (1 - α) * β /
              (2 * β * Real.sqrt ((1 - α) * w / ((1 + α) * p 1)) *
                Real.sqrt ((1 - α) * w / ((1 + α) * p 1))) *
              (y 1 - (1 - α) * w / ((1 + α) * p 1)) =
              (1 + α) * p 1 / (2 * w) * y 1 - (1 - α) / 2 := by
            field_simp
            nlinarith [hsq]
          have hc2' : (1 - α) / (2 * β * Real.sqrt ((1 - α) * w / ((1 + α) * p 1))) *
              y 2 ≤ (1 + α) * p 2 / (2 * w) * y 2 :=
            mul_le_mul_of_nonneg_right hc2 hy2nn
          have hsum : Real.log (fn29Utility α β y) -
              Real.log (fn29Utility α β (fn29Demand α β p w)) ≤ 0 := by
            have hsne : Real.sqrt ((1 - α) * w / ((1 + α) * p 1)) ≠ 0 :=
              (Real.sqrt_pos.2 (by positivity)).ne'
            have h1' := mul_le_mul_of_nonneg_right hc0.le (show (0 : ℝ) ≤ 2 * w by positivity)
            have h2' := mul_le_mul_of_nonneg_right hc1.le (show (0 : ℝ) ≤ 2 * w by positivity)
            have h3' := mul_le_mul_of_nonneg_right hc2' (show (0 : ℝ) ≤ 2 * w by positivity)
            have ht' := mul_le_mul_of_nonneg_right htan (show (0 : ℝ) ≤ 2 * w by positivity)
            field_simp [hsne] at h1' h2' h3' ht' ⊢
            nlinarith
          have hlog := (Real.log_le_log_iff (by positivity) ht0).mp (by linarith)
          exact hlog
        · -- Interior regime: all three coefficients equal `p_l / W`.
          have hw' : fn29CritWealth α β p ≤ w := le_of_not_ge hc
          rw [fn29Demand_interior hα0 hα1 hβ hp hw'] at htan
          simp only [fn29_vec3_zero, fn29_vec3_one, fn29_vec3_two] at htan
          have hW : 0 < fn29FullIncome β p w := by
            unfold fn29FullIncome
            positivity
          have hs : Real.sqrt (β ^ 2 * p 2 ^ 2 / p 1 ^ 2) = β * p 2 / p 1 := by
            rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
            field_simp
          rw [hs] at htan
          have hg : (1 - α) * fn29FullIncome β p w / p 2 - 2 * β ^ 2 * p 2 / p 1 +
              2 * β * (β * p 2 / p 1) = (1 - α) * fn29FullIncome β p w / p 2 := by
            field_simp
            ring
          rw [hg] at htan
          have hc0 : α / (α * fn29FullIncome β p w / p 0) *
              (y 0 - α * fn29FullIncome β p w / p 0) =
              p 0 / fn29FullIncome β p w * y 0 - α := by
            field_simp
            ring
          have hc1 : (1 - α) * β / ((1 - α) * fn29FullIncome β p w / p 2 * (β * p 2 / p 1)) *
              (y 1 - β ^ 2 * p 2 ^ 2 / p 1 ^ 2) =
              p 1 / fn29FullIncome β p w * y 1 - (1 - α) := by
            field_simp
            ring
          have hc2 : (1 - α) / ((1 - α) * fn29FullIncome β p w / p 2) *
              (y 2 - β ^ 2 * p 2 ^ 2 / p 1 ^ 2) =
              p 2 / fn29FullIncome β p w * y 2 -
                p 2 * (β ^ 2 * p 2 ^ 2 / p 1 ^ 2) / fn29FullIncome β p w := by
            field_simp
            ring
          have hsum : Real.log (fn29Utility α β y) -
              Real.log (fn29Utility α β (fn29Demand α β p w)) ≤ 0 := by
            have hWw : p 0 * (α * fn29FullIncome β p w / p 0) +
                p 1 * (β ^ 2 * p 2 ^ 2 / p 1 ^ 2) +
                p 2 * ((1 - α) * fn29FullIncome β p w / p 2 - 2 * β ^ 2 * p 2 / p 1) = w := by
              field_simp
              unfold fn29FullIncome
              ring
            have ht' := mul_le_mul_of_nonneg_right htan (show (0 : ℝ) ≤ fn29FullIncome β p w by
              positivity)
            field_simp at hc0 hc1 hc2 ht' ⊢
            nlinarith
          have hlog := (Real.log_le_log_iff (by positivity) ht0).mp (by linarith)
          exact hlog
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
        have hg : y 2 + 2 * β * Real.sqrt (y 1) = 0 := le_antisymm h (by
          have := hy.1 1
          have := hy.1 2
          positivity)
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
      by_cases hc : w < fn29CritWealth α β p
      · -- Strictly inside the corner regime: `y₂ > 0` would make the sum strictly negative.
        rw [fn29Demand_corner hc.le] at htan ⊢
        simp only [fn29_vec3_zero, fn29_vec3_one, fn29_vec3_two, add_zero] at htan ⊢
        set s := Real.sqrt ((1 - α) * w / ((1 + α) * p 1)) with hs
        have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
        have hsq : s ^ 2 = (1 - α) * w / ((1 + α) * p 1) := Real.sq_sqrt (by positivity)
        have hc2 : (1 - α) / (2 * β * s) < (1 + α) * p 2 / (2 * w) := by
          rw [div_lt_div_iff₀ (by positivity : 0 < 2 * β * s) (by positivity : 0 < 2 * w)]
          have hstep : (1 - α) * w < (1 + α) * β * p 2 * s := by
            rw [← sq_lt_sq₀ (by positivity) (by positivity)]
            have hsq' : ((1 + α) * β * p 2 * s) ^ 2 =
                (1 + α) ^ 2 * β ^ 2 * p 2 ^ 2 * ((1 - α) * w / ((1 + α) * p 1)) := by
              rw [mul_pow, hsq]
              ring
            rw [hsq']
            have hws : w < (1 + α) / (1 - α) * (β ^ 2 * p 2 ^ 2 / p 1) := hc
            have hcancel : (1 + α) ^ 2 * β ^ 2 * p 2 ^ 2 * ((1 - α) * w / ((1 + α) * p 1)) =
                ((1 + α) * (1 - α) * β ^ 2 * p 2 ^ 2 / p 1) * w := by
              field_simp
              ring
            rw [hcancel]
            have hmul := mul_lt_mul_of_pos_right hws (show 0 < (1 - α) * p 1 by positivity)
            field_simp at hmul ⊢
            nlinarith
          nlinarith
        have hc0 : α / (2 * α * w / ((1 + α) * p 0)) * (y 0 - 2 * α * w / ((1 + α) * p 0)) =
            (1 + α) * p 0 / (2 * w) * y 0 - (1 + α) / 2 := by
          field_simp
          ring
        have hc1 : (1 - α) * β / (2 * β * s * s) * (y 1 - (1 - α) * w / ((1 + α) * p 1)) =
            (1 + α) * p 1 / (2 * w) * y 1 - (1 - α) / 2 := by
          field_simp
          nlinarith [hsq]
        have hlin : (1 + α) * p 0 * (y 0 - 2 * α * w / ((1 + α) * p 0)) +
            (1 + α) * p 1 * (y 1 - (1 - α) * w / ((1 + α) * p 1)) +
            (2 * w) * ((1 - α) / (2 * β * s)) * y 2 ≤ 0 := by
          have ht' := mul_le_mul_of_nonneg_right htan (show (0 : ℝ) ≤ 2 * w by positivity)
          field_simp [hs0.ne'] at hc0 hc1 ht' ⊢
          nlinarith
        have hy2 : y 2 = 0 := by
          by_contra h
          have hy2pos : 0 < y 2 := lt_of_le_of_ne (hy.1 2) (Ne.symm h)
          have hstrict := mul_lt_mul_of_pos_right hc2 hy2pos
          have hmul := mul_lt_mul_of_pos_left hstrict (show 0 < 2 * w by positivity)
          have hxw : p 0 * (2 * α * w / ((1 + α) * p 0)) +
              p 1 * ((1 - α) * w / ((1 + α) * p 1)) = w := by
            field_simp
            ring
          nlinarith
        have hxw : p 0 * (2 * α * w / ((1 + α) * p 0)) +
            p 1 * ((1 - α) * w / ((1 + α) * p 1)) = w := by
          field_simp
          ring
        have hy0' : y 0 = 2 * α * w / ((1 + α) * p 0) := by
          rw [hy2] at hlin
          nlinarith
        have hy1' : y 1 = (1 - α) * w / ((1 + α) * p 1) := by
          rw [hy2] at hlin
          nlinarith
        rw [hy0', hy1', hy2]
      · -- Interior regime (including the boundary `w = w*(p)`).
        have hw' : fn29CritWealth α β p ≤ w := le_of_not_gt hc
        rw [fn29Demand_interior hα0 hα1 hβ hp hw'] at htan ⊢
        simp only [fn29_vec3_zero, fn29_vec3_one, fn29_vec3_two] at htan ⊢
        have hW : 0 < fn29FullIncome β p w := by
          unfold fn29FullIncome
          positivity
        have hs : Real.sqrt (β ^ 2 * p 2 ^ 2 / p 1 ^ 2) = β * p 2 / p 1 := by
          rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
          field_simp
        rw [hs] at htan
        have hg : (1 - α) * fn29FullIncome β p w / p 2 - 2 * β ^ 2 * p 2 / p 1 +
            2 * β * (β * p 2 / p 1) = (1 - α) * fn29FullIncome β p w / p 2 := by
          field_simp
          ring
        rw [hg] at htan
        have hc0 : α / (α * fn29FullIncome β p w / p 0) *
            (y 0 - α * fn29FullIncome β p w / p 0) =
            p 0 / fn29FullIncome β p w * y 0 - α := by
          field_simp
          ring
        have hc1 : (1 - α) * β / ((1 - α) * fn29FullIncome β p w / p 2 * (β * p 2 / p 1)) *
            (y 1 - β ^ 2 * p 2 ^ 2 / p 1 ^ 2) =
            p 1 / fn29FullIncome β p w * y 1 - (1 - α) := by
          field_simp
          ring
        have hc2 : (1 - α) / ((1 - α) * fn29FullIncome β p w / p 2) *
            (y 2 - β ^ 2 * p 2 ^ 2 / p 1 ^ 2) =
            p 2 / fn29FullIncome β p w * y 2 -
              p 2 * (β ^ 2 * p 2 ^ 2 / p 1 ^ 2) / fn29FullIncome β p w := by
          field_simp
          ring
        have hWw : p 0 * (α * fn29FullIncome β p w / p 0) +
            p 1 * (β ^ 2 * p 2 ^ 2 / p 1 ^ 2) +
            p 2 * ((1 - α) * fn29FullIncome β p w / p 2 - 2 * β ^ 2 * p 2 / p 1) = w := by
          field_simp
          unfold fn29FullIncome
          ring
        have hlin : p 0 * (y 0 - α * fn29FullIncome β p w / p 0) +
            p 1 * (y 1 - β ^ 2 * p 2 ^ 2 / p 1 ^ 2) +
            p 2 * (y 2 - ((1 - α) * fn29FullIncome β p w / p 2 - 2 * β ^ 2 * p 2 / p 1)) ≤ 0 := by
          have ht' := mul_le_mul_of_nonneg_right htan (show (0 : ℝ) ≤ fn29FullIncome β p w by
            positivity)
          field_simp at hc0 hc1 hc2 ht' ⊢
          nlinarith
        have hy0' : y 0 = α * fn29FullIncome β p w / p 0 := by nlinarith
        have hy1' : y 1 = β ^ 2 * p 2 ^ 2 / p 1 ^ 2 := by nlinarith
        have hy2' : y 2 = (1 - α) * fn29FullIncome β p w / p 2 - 2 * β ^ 2 * p 2 / p 1 := by
          nlinarith
        rw [hy0', hy1', hy2']
    · -- Zero wealth: both bundles are `0`.
      subst w
      rw [budgetSet_zero_wealth hp, Set.mem_singleton_iff] at hy ⊢
      rw [hy, fn29Demand_zero_wealth hα0 hα1 hβ hp]
  · rintro rfl
    exact ⟨fn29Demand_mem_budgetSet hα0 hα1 hβ hp hw |>.1,
      fun y hy => fn29Utility_le_demand hα0 hα1 hβ hp hw hy⟩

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
    · rw [fn29Demand_corner hc, fn29Indirect, if_pos hc, fn29IndirectCorner]
      simp only [fn29_vec3_zero, fn29_vec3_one, fn29_vec3_two, add_zero]
      have hx0 : 0 < 2 * α * w / ((1 + α) * p 0) := by positivity
      have hx1 : 0 < (1 - α) * w / ((1 + α) * p 1) := by positivity
      have hs : 0 < Real.sqrt ((1 - α) * w / ((1 + α) * p 1)) := Real.sqrt_pos.2 hx1
      have hKc := fn29Kc_pos hα0 hα1 hβ
      have hden : 0 < p 0 ^ α * p 1 ^ ((1 - α) / 2) := by positivity
      have hLHS : 0 < (2 * α * w / ((1 + α) * p 0)) ^ α *
          (2 * β * Real.sqrt ((1 - α) * w / ((1 + α) * p 1))) ^ (1 - α) := by positivity
      have hRHS : 0 < (2 * α ^ α * β ^ (1 - α) * (1 - α) ^ ((1 - α) / 2) /
          (1 + α) ^ ((1 + α) / 2)) * w ^ ((1 + α) / 2) / (p 0 ^ α * p 1 ^ ((1 - α) / 2)) := by
        positivity
      apply Real.log_injOn_pos hLHS hRHS
      rw [Real.log_mul (Real.rpow_pos_of_pos hx0 _).ne'
        (Real.rpow_pos_of_pos (by positivity : 0 < 2 * β *
          Real.sqrt ((1 - α) * w / ((1 + α) * p 1))).ne'),
        Real.log_rpow hx0, Real.log_rpow (by positivity : 0 < 2 * β *
          Real.sqrt ((1 - α) * w / ((1 + α) * p 1))),
        Real.log_mul (by positivity : (2 : ℝ) * β ≠ 0) hs.ne',
        Real.log_sqrt hx1.le, Real.log_div hx0.ne' (by positivity : (1 + α) * p 0 ≠ 0),
        Real.log_div hx1.ne' (by positivity : (1 + α) * p 1 ≠ 0)]
      rw [Real.log_div hKc.ne' hden.ne', Real.log_mul hKc.ne' (by positivity),
        Real.log_rpow hw0, Real.log_div (by positivity : (2 : ℝ) * α ^ α * β ^ (1 - α) *
          (1 - α) ^ ((1 - α) / 2) ≠ 0) (by positivity : (1 + α) ^ ((1 + α) / 2) ≠ 0)]
      rw [Real.log_mul (by positivity : (2 : ℝ) * α ^ α * β ^ (1 - α) ≠ 0) (by positivity),
        Real.log_mul (by positivity : (2 : ℝ) * α ^ α ≠ 0) (by positivity),
        Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : α ^ α ≠ 0),
        Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_rpow hα0, Real.log_rpow hβ,
        Real.log_rpow h1, Real.log_rpow h2, Real.log_mul hp0.ne' hp1.ne',
        Real.log_mul h2.ne' hp0.ne', Real.log_mul h2.ne' hp1.ne',
        Real.log_rpow hp0, Real.log_rpow hp1, Real.log_rpow hp0, Real.log_rpow hp1]
      ring
    · rw [fn29Demand_interior hα0 hα1 hβ hp (le_of_not_ge hc), fn29Indirect, if_neg hc]
      simp only [fn29_vec3_zero, fn29_vec3_one, fn29_vec3_two]
      have hW : 0 < fn29FullIncome β p w := by
        unfold fn29FullIncome
        positivity
      have hs : Real.sqrt (β ^ 2 * p 2 ^ 2 / p 1 ^ 2) = β * p 2 / p 1 := by
        rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
        field_simp
      rw [hs]
      have hg : (1 - α) * fn29FullIncome β p w / p 2 - 2 * β ^ 2 * p 2 / p 1 +
          2 * β * (β * p 2 / p 1) = (1 - α) * fn29FullIncome β p w / p 2 := by
        field_simp
        ring
      rw [hg]
      have hx0 : 0 < α * fn29FullIncome β p w / p 0 := by positivity
      have hx2 : 0 < (1 - α) * fn29FullIncome β p w / p 2 := by positivity
      have hC := fn29Const_pos hα0 hα1 hp
      apply Real.log_injOn_pos (by positivity) (by positivity)
      rw [Real.log_mul (Real.rpow_pos_of_pos hx0 _).ne' (Real.rpow_pos_of_pos hx2 _).ne',
        Real.log_rpow hx0, Real.log_rpow hx2, fn29Const,
        Real.log_mul hC.ne' hW.ne', Real.log_mul (by positivity : (α / p 0) ^ α ≠ 0)
          (by positivity : ((1 - α) / p 2) ^ (1 - α) ≠ 0),
        Real.log_rpow (div_pos hα0 hp0), Real.log_rpow (div_pos h1 hp2),
        Real.log_div hx0.ne' hp0.ne', Real.log_div hx2.ne' hp2.ne',
        Real.log_div hα0.ne' hp0.ne', Real.log_div h1.ne' hp2.ne']
      ring
  · subst w
    rw [fn29Demand_zero_wealth hα0 hα1 hβ hp, fn29Indirect]
    have hc : (0 : ℝ) ≤ fn29CritWealth α β p := le_of_lt (fn29CritWealth_pos hα0 hα1 hβ hp)
    rw [if_pos hc, fn29IndirectCorner, Real.zero_rpow (by positivity : (1 + α) / 2 ≠ 0)]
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

