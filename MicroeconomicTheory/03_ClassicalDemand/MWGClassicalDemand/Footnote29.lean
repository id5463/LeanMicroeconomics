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
  have hD : 0 < (y 2 + 2 * β * Real.sqrt (y 1)) ^ (1 - α) :=
    Real.rpow_pos_of_pos (by positivity) _
  exact mul_lt_mul hA hC (Real.rpow_nonneg (by positivity) _) (by positivity)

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
        have hC : 0 < (x 2 + c + 2 * β * Real.sqrt (x 1 + c)) ^ (1 - α) :=
          Real.rpow_pos_of_pos (by positivity) _
        simp only [fn29Utility, Pi.add_apply]
        exact mul_lt_mul hA hB (Real.rpow_nonneg (by positivity) _) (by positivity)
      · have hzero' : x 0 = 0 := hzero.symm
        simp only [fn29Utility, Pi.add_apply, hzero', Real.zero_rpow hα0.ne', zero_mul]
        have : 0 < (x 0 + c) ^ α * (x 2 + c + 2 * β * Real.sqrt (x 1 + c)) ^ (1 - α) := by
          apply mul_pos (Real.rpow_pos_of_pos (by linarith) _)
          apply Real.rpow_pos_of_pos
          positivity
        linarith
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
    refine ⟨⟨fun l => by
      fin_cases l
      · exact add_nonneg (mul_nonneg ha (hx.1 0)) (mul_nonneg (by linarith) (hy.1 0))
      · exact add_nonneg (mul_nonneg ha (hx.1 1)) (mul_nonneg (by linarith) (hy.1 1))
      · exact add_nonneg (mul_nonneg ha (hx.1 2)) (mul_nonneg (by linarith) (hy.1 2)), ?_⟩⟩
    have hg : 0 < (a • x + (1 - a) • y) 2 + 2 * β * Real.sqrt ((a • x + (1 - a) • y) 1) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
    exact mul_pos (Real.rpow_pos_of_pos (by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity) _)
      (Real.rpow_pos_of_pos hg _)
  · intro x hx y hy hxy θ hθ0 hθ1 t htx hty
    obtain ⟨hx0, hxg⟩ := fn29_pos_parts hα0 hα1 hx.1 hx.2
    obtain ⟨hy0, hyg⟩ := fn29_pos_parts hα0 hα1 hy.1 hy.2
    have ht0 : 0 < t := lt_of_lt_of_le hx.2 htx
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
    by_cases hpair : x 0 = y 0 ∧ x 2 + 2 * β * Real.sqrt (x 1) =
        y 2 + 2 * β * Real.sqrt (y 1)
    · -- Same `(x₁, x₃ + 2β√x₂)` but `x ≠ y` forces `x₂ ≠ y₂`; strict √ concavity applies.
      have h1ne : x 1 ≠ y 1 := by
        intro h1eq
        apply hxy
        funext l
        fin_cases l
        · exact hpair.1
        · exact h1eq
        · have := hpair.2
          rw [h1eq] at this
          linarith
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
      have := mul_lt_mul_of_pos_left hpow (Real.rpow_pos_of_pos hx0 α)
      rw [hz0'] at *
      unfold fn29Utility
      linarith
    · -- Distinct `(x₁, x₃ + 2β√x₂)`: strict quasiconcavity of Cobb-Douglas via `log`.
      have hlogx : Real.log t ≤ α * Real.log (x 0) +
          (1 - α) * Real.log (x 2 + 2 * β * Real.sqrt (x 1)) := by
        rw [← Real.log_rpow ht0]
        have hux : t ≤ x 0 ^ α * (x 2 + 2 * β * Real.sqrt (x 1)) ^ (1 - α) := htx
        have hlog := (Real.log_le_log_iff ht0 (by positivity)).2 hux
        rwa [Real.log_mul (Real.rpow_pos_of_pos hx0 _).ne'
          (Real.rpow_pos_of_pos hxg _).ne', Real.log_rpow hx0, Real.log_rpow hxg] at hlog
      have hlogy : Real.log t ≤ α * Real.log (y 0) +
          (1 - α) * Real.log (y 2 + 2 * β * Real.sqrt (y 1)) := by
        rw [← Real.log_rpow ht0]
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
          have h1 := Real.strictConcaveOn_log_Ioi.2 hxg hyg hgne hθ0 hθ1' (by ring)
          simp only [smul_eq_mul] at h1
          rw [h0ne] at *
          have h2 : θ * y 0 + (1 - θ) * y 0 = y 0 := by ring
          rw [h2] at *
          nlinarith
        · have h1 := Real.strictConcaveOn_log_Ioi.2 hx0 hy0 h0ne hθ0 hθ1' (by ring)
          have h2 := Real.strictConcaveOn_log_Ioi.concaveOn.2 hxg hyg hθ0.le hθ1'.le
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
      exact (Real.log_lt_log_iff ht0 (by positivity)).mp hlogz'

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
  · have hconv := (fn29Utility_strictlyQuasiconcaveOn_pos hα0 hα1 hβ).1
    intro x hx y hy a b ha hb hab
    have hx' : x ∈ {x ∈ nonnegOrthant 3 | 0 < fn29Utility α β x} :=
      ⟨hx.1, lt_of_lt_of_le hr hx.2⟩
    have hy' : y ∈ {x ∈ nonnegOrthant 3 | 0 < fn29Utility α β x} :=
      ⟨hy.1, lt_of_lt_of_le hr hy.2⟩
    exact ⟨(convex_nonnegOrthant 3) hx.1 hy.1 ha hb hab,
      (hconv hx' hy' ha hb hab).2⟩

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
    · simp only [Matrix.cons_val_zero, fn29FullIncome, fn29CritWealth] at *
      field_simp
      ring
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, fn29FullIncome,
        fn29CritWealth] at *
      field_simp
      ring
    · simp only [Matrix.cons_val_two, fn29FullIncome, fn29CritWealth] at *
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
      · fin_cases l <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_fin_one] <;> positivity
      · rw [fn29_dotProduct]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_fin_one]
        field_simp
        ring_nf
        exact le_rfl
    · rw [fn29_dotProduct]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_fin_one]
      field_simp
      ring
  · rw [fn29Demand_interior hα0 hα1 hβ hp (le_of_not_ge hc)]
    have hw' : (1 + α) / (1 - α) * (β ^ 2 * p 2 ^ 2 / p 1) ≤ w := le_of_not_ge hc
    have hx2 : 0 ≤ (1 - α) * fn29FullIncome β p w / p 2 - 2 * β ^ 2 * p 2 / p 1 := by
      rw [sub_nonneg, div_le_div_iff₀ hp2 hp1]
      unfold fn29FullIncome
      have hβ2 : 0 ≤ β ^ 2 * p 2 ^ 2 / p 1 := by positivity
      have hmul := mul_le_mul_of_nonneg_right hw' (show 0 ≤ p 1 * p 2 by positivity)
      field_simp at hmul ⊢
      nlinarith
    constructor
    · refine ⟨fun l => ?_, ?_⟩
      · fin_cases l
        · simp only [Matrix.cons_val_zero]
          exact div_nonneg (mul_nonneg hα0.le (by unfold fn29FullIncome; positivity)) hp0.le
        · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
          positivity
        · simp only [Matrix.cons_val_two]
          exact hx2
      · rw [fn29_dotProduct]
    · rw [fn29_dotProduct]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_fin_one, fn29FullIncome]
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
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_fin_one]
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
      · rw [sub_pos, div_lt_div_iff₀ hp2 hp1]
        unfold fn29FullIncome
        have hmul := mul_lt_mul_of_pos_right hlt (show 0 < p 1 * p 2 by positivity)
        field_simp at hmul ⊢
        nlinarith
      · have heq' := heq
        rw [fn29CritWealth] at heq'
        have : (1 - α) * fn29FullIncome β p w / p 2 = 2 * β ^ 2 * p 2 / p 1 := by
          unfold fn29FullIncome
          field_simp at heq' ⊢
          nlinarith
        linarith
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_fin_one]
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
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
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
    nlinarith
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
  rw [hlogx, hlogy, e0, eg]
  have hmul0 := mul_le_mul_of_nonneg_left h0 hα0.le
  have hmulg := mul_le_mul_of_nonneg_left (hg.trans (by linarith [htan'])) h1.le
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
  rcases hw.lt_or_eq with hw0 | hw0
  · obtain ⟨hx0, hx1, hxg⟩ := fn29Demand_pos_parts hα0 hα1 hβ hp hw0
    have ht0 : 0 < fn29Utility α β (fn29Demand α β p w) :=
      mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.rpow_pos_of_pos hxg _)
    by_cases hy0 : y 0 = 0
    · have : fn29Utility α β y = 0 := by
        simp [fn29Utility, hy0, Real.zero_rpow hα0.ne']
      rw [this]
      exact ht0.le
    · have hy0' : 0 < y 0 := lt_of_le_of_ne (hy.1 0) (Ne.symm hy0)
      by_cases hyg : y 2 + 2 * β * Real.sqrt (y 1) = 0
      · have : fn29Utility α β y = 0 := by
          simp [fn29Utility, hyg, Real.zero_rpow h1.ne']
        rw [this]
        exact ht0.le
      · have hyg' : 0 < y 2 + 2 * β * Real.sqrt (y 1) :=
          lt_of_le_of_ne (by positivity) (Ne.symm hyg)
        have htan := fn29_log_sub_log_le hα0 hα1 hβ hp hw0 hy hy0' hyg'
        have hpy : p 0 * y 0 + p 1 * y 1 + p 2 * y 2 ≤ w := by
          simpa [fn29_dotProduct] using hy.2
        by_cases hc : w ≤ fn29CritWealth α β p
        · -- Corner regime: `x₃* = 0`, coefficients of `y₀, y₁` equal `(1+α)p₀/(2w)`,
          -- `(1+α)p₁/(2w)`, and coefficient of `y₂` is at most `(1+α)p₂/(2w)`.
          rw [fn29Demand_corner hc] at htan ⊢
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_fin_one, add_zero] at htan
          have hwpos : 0 < w := hw0
          have hs : Real.sqrt ((1 - α) * w / ((1 + α) * p 1)) =
              Real.sqrt ((1 - α) * w) / Real.sqrt ((1 + α) * p 1) := by
            rw [Real.sqrt_div (by positivity)]
          have hsq : Real.sqrt ((1 - α) * w) ^ 2 = (1 - α) * w :=
            Real.sq_sqrt (by positivity)
          have hsq' : Real.sqrt ((1 + α) * p 1) ^ 2 = (1 + α) * p 1 :=
            Real.sq_sqrt (by positivity)
          have hs0 : 0 < Real.sqrt ((1 - α) * w) := Real.sqrt_pos.2 (by positivity)
          have hs1 : 0 < Real.sqrt ((1 + α) * p 1) := Real.sqrt_pos.2 (by positivity)
          rw [hs] at htan
          have hc2 : (1 - α) / (2 * β * Real.sqrt ((1 - α) * w / ((1 + α) * p 1))) ≤
              (1 + α) * p 2 / (2 * w) := by
            rw [hs, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
            rw [div_mul_eq_mul_div, le_div_iff₀ hs0]
            have hws : w ≤ (1 + α) / (1 - α) * (β ^ 2 * p 2 ^ 2 / p 1) := hc
            have hβs : 0 < β * p 2 := by positivity
            have hkey : (1 - α) * w ≤ ((1 + α) * β * p 2) ^ 2 / ((1 + α) * p 1) := by
              rw [le_div_iff₀ (by positivity)]
              have := mul_le_mul_of_nonneg_right hws (show 0 ≤ (1 - α) * ((1 + α) * p 1) by
                positivity)
              field_simp at this ⊢
              nlinarith
            have hsqrt_le : Real.sqrt ((1 - α) * w) ≤
                (β * p 2) * Real.sqrt ((1 + α) * p 1) / (1 + α) := by
              rw [← sq_le_sq₀ (by positivity) (by positivity)]
              rw [hsq]
              have hsq'' : ((β * p 2) * Real.sqrt ((1 + α) * p 1) / (1 + α)) ^ 2 =
                  (β * p 2) ^ 2 * ((1 + α) * p 1) / (1 + α) ^ 2 := by
                rw [div_pow, mul_pow, hsq']
              rw [hsq'']
              have := mul_le_mul_of_nonneg_right hws (show 0 ≤ (1 - α) * (1 + α) * p 1 by
                positivity)
              field_simp at this ⊢
              nlinarith
            have hmul := mul_le_mul_of_nonneg_left hsqrt_le (show 0 ≤ (1 + α) * p 1 by
              positivity)
            field_simp at hmul ⊢
            nlinarith
          have hc0 : α / (2 * α * w / ((1 + α) * p 0)) * (y 0 - 2 * α * w / ((1 + α) * p 0)) =
              (1 + α) * p 0 / (2 * w) * y 0 - (1 + α) / 2 := by
            field_simp
            ring
          have hc1 : (1 - α) * β /
              (2 * β * Real.sqrt ((1 - α) * w / ((1 + α) * p 1)) *
                Real.sqrt ((1 - α) * w / ((1 + α) * p 1))) *
              (y 1 - (1 - α) * w / ((1 + α) * p 1)) =
              (1 + α) * p 1 / (2 * w) * y 1 - (1 - α) / 2 := by
            have hsq'' : Real.sqrt ((1 - α) * w / ((1 + α) * p 1)) ^ 2 =
                (1 - α) * w / ((1 + α) * p 1) := Real.sq_sqrt (by positivity)
            field_simp
            nlinarith
          have hc2' : (1 - α) / (2 * β * Real.sqrt ((1 - α) * w / ((1 + α) * p 1))) *
              y 2 ≤ (1 + α) * p 2 / (2 * w) * y 2 :=
            mul_le_mul_of_nonneg_right hc2 (hy 2)
          have hsum : Real.log (fn29Utility α β y) -
              Real.log (fn29Utility α β (fn29Demand α β p w)) ≤ 0 := by
            have hle := mul_le_mul_of_nonneg_right hc2 (hy 2)
            nlinarith [htan, hc0, hc1, hc2', hpy]
          have hlog := (Real.log_le_log_iff (by positivity) ht0).mp (by linarith)
          exact hlog
        · -- Interior regime: all three coefficients equal `p_l / W`.
          have hw' : fn29CritWealth α β p ≤ w := le_of_not_ge hc
          rw [fn29Demand_interior hα0 hα1 hβ hp hw'] at htan ⊢
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_fin_one] at htan
          have hW : 0 < fn29FullIncome β p w := by
            unfold fn29FullIncome
            positivity
          have hs : Real.sqrt (β ^ 2 * p 2 ^ 2 / p 1 ^ 2) = β * p 2 / p 1 := by
            rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
            field_simp
          rw [hs] at htan
          have hc0 : α / (α * fn29FullIncome β p w / p 0) *
              (y 0 - α * fn29FullIncome β p w / p 0) =
              p 0 / fn29FullIncome β p w * y 0 - α := by
            field_simp
            ring
          have hc1 : (1 - α) * β /
              (((1 - α) * fn29FullIncome β p w / p 2 - 2 * β ^ 2 * p 2 / p 1 +
                2 * β * (β * p 2 / p 1)) * (β * p 2 / p 1)) *
              (y 1 - β ^ 2 * p 2 ^ 2 / p 1 ^ 2) =
              p 1 / fn29FullIncome β p w * y 1 - (1 - α) := by
            have hg : (1 - α) * fn29FullIncome β p w / p 2 - 2 * β ^ 2 * p 2 / p 1 +
                2 * β * (β * p 2 / p 1) = (1 - α) * fn29FullIncome β p w / p 2 := by
              field_simp
              ring
            rw [hg]
            field_simp
            ring
          have hc2 : (1 - α) /
              ((1 - α) * fn29FullIncome β p w / p 2 - 2 * β ^ 2 * p 2 / p 1 +
                2 * β * (β * p 2 / p 1)) *
              (y 2 - (β ^ 2 * p 2 ^ 2 / p 1 ^ 2)) =
              p 2 / fn29FullIncome β p w * y 2 - p 2 * (β ^ 2 * p 2 ^ 2 / p 1 ^ 2) /
                fn29FullIncome β p w := by
            have hg : (1 - α) * fn29FullIncome β p w / p 2 - 2 * β ^ 2 * p 2 / p 1 +
                2 * β * (β * p 2 / p 1) = (1 - α) * fn29FullIncome β p w / p 2 := by
              field_simp
              ring
            rw [hg]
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
            nlinarith [htan, hc0, hc1, hc2, hpy, hWw]
          have hlog := (Real.log_le_log_iff (by positivity) ht0).mp (by linarith)
          exact hlog
  · -- Zero wealth: the budget set is `{0}`.
    rw [← hw0, budgetSet_zero_wealth hp, Set.mem_singleton_iff] at hy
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
      have hy0 : 0 < y 0 := by
        by_contra h
        push Not at h
        have : y 0 = 0 := le_antisymm h (hy.1 0)
        have ht0 : 0 < fn29Utility α β (fn29Demand α β p w) :=
          mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.rpow_pos_of_pos hxg _)
        simp [fn29Utility, this, Real.zero_rpow hα0.ne'] at heq
        linarith
      have hyg : 0 < y 2 + 2 * β * Real.sqrt (y 1) := by
        by_contra h
        push Not at h
        have h1 : 0 < 1 - α := by linarith
        have hg : y 2 + 2 * β * Real.sqrt (y 1) = 0 := le_antisymm h (by positivity)
        have ht0 : 0 < fn29Utility α β (fn29Demand α β p w) :=
          mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.rpow_pos_of_pos hxg _)
        simp [fn29Utility, hg, Real.zero_rpow h1.ne'] at heq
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
      have hsx : 0 < Real.sqrt (fn29Demand α β p w 1) := Real.sqrt_pos.2 hx1
      have hsy : 0 ≤ Real.sqrt (y 1) := Real.sqrt_nonneg _
      have hlog0 : Real.log (y 0 / fn29Demand α β p w 0) ≤
          y 0 / fn29Demand α β p w 0 - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
      have hlogg : Real.log ((y 2 + 2 * β * Real.sqrt (y 1)) /
          (fn29Demand α β p w 2 + 2 * β * Real.sqrt (fn29Demand α β p w 1))) ≤
          (y 2 + 2 * β * Real.sqrt (y 1)) /
            (fn29Demand α β p w 2 + 2 * β * Real.sqrt (fn29Demand α β p w 1)) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hyg hxg)
      have htan1 : 2 * β * Real.sqrt (y 1) - 2 * β * Real.sqrt (fn29Demand α β p w 1) ≤
          β / Real.sqrt (fn29Demand α β p w 1) * (y 1 - fn29Demand α β p w 1) := by
        have h := (sq_tangent (a := Real.sqrt (fn29Demand α β p w 1))
          (b := y 1) (hy.1 1)).1
        rw [Real.sq_sqrt hx1.le] at h
        rw [div_mul_eq_mul_div, le_div_iff₀ hsx]
        nlinarith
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
      rw [Real.log_div hy0.ne' hx0.ne'] at hlog0
      rw [Real.log_div hyg.ne' hxg.ne'] at hlogg
      by_cases hc : w < fn29CritWealth α β p
      · -- Strictly inside the corner regime: `y₂ > 0` would make the sum strictly negative.
        rw [fn29Demand_corner hc.le] at htan ⊢
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_fin_one, add_zero] at htan ⊢
        have hs : Real.sqrt ((1 - α) * w / ((1 + α) * p 1)) =
            Real.sqrt ((1 - α) * w) / Real.sqrt ((1 + α) * p 1) := by
          rw [Real.sqrt_div (by positivity)]
        have hs0 : 0 < Real.sqrt ((1 - α) * w) := Real.sqrt_pos.2 (by positivity)
        have hs1 : 0 < Real.sqrt ((1 + α) * p 1) := Real.sqrt_pos.2 (by positivity)
        have hsq0 := Real.sq_sqrt (show 0 ≤ (1 - α) * w by positivity)
        have hsq1 := Real.sq_sqrt (show 0 ≤ (1 + α) * p 1 by positivity)
        have hc2 : (1 - α) / (2 * β * Real.sqrt ((1 - α) * w / ((1 + α) * p 1))) <
            (1 + α) * p 2 / (2 * w) := by
          rw [hs, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
          rw [div_mul_eq_mul_div, lt_div_iff₀ hs0]
          have hws : w < (1 + α) / (1 - α) * (β ^ 2 * p 2 ^ 2 / p 1) := hc
          have hkey : (1 - α) * w < ((1 + α) * β * p 2) ^ 2 / ((1 + α) * p 1) := by
            rw [lt_div_iff₀ (by positivity)]
            have := mul_lt_mul_of_pos_right hws (show 0 < (1 - α) * ((1 + α) * p 1) by
              positivity)
            field_simp at this ⊢
            nlinarith
          have hsqrt_lt : Real.sqrt ((1 - α) * w) <
              (β * p 2) * Real.sqrt ((1 + α) * p 1) / (1 + α) := by
            rw [← sq_lt_sq₀ (by positivity) (by positivity), hsq0]
            have hsq'' : ((β * p 2) * Real.sqrt ((1 + α) * p 1) / (1 + α)) ^ 2 =
                (β * p 2) ^ 2 * ((1 + α) * p 1) / (1 + α) ^ 2 := by
              rw [div_pow, mul_pow, hsq1]
            rw [hsq'']
            have := mul_lt_mul_of_pos_right hws (show 0 < (1 - α) * (1 + α) * p 1 by
              positivity)
            field_simp at this ⊢
            nlinarith
          have hmul := mul_lt_mul_of_pos_left hsqrt_lt (show 0 < (1 + α) * p 1 by positivity)
          field_simp at hmul ⊢
          nlinarith
        have hc0 : α / (2 * α * w / ((1 + α) * p 0)) *
            (y 0 - 2 * α * w / ((1 + α) * p 0)) =
            (1 + α) * p 0 / (2 * w) * y 0 - (1 + α) / 2 := by
          field_simp
          ring
        have hc1 : (1 - α) * β /
            (2 * β * Real.sqrt ((1 - α) * w / ((1 + α) * p 1)) *
              Real.sqrt ((1 - α) * w / ((1 + α) * p 1))) *
            (y 1 - (1 - α) * w / ((1 + α) * p 1)) =
            (1 + α) * p 1 / (2 * w) * y 1 - (1 - α) / 2 := by
          have hsq'' : Real.sqrt ((1 - α) * w / ((1 + α) * p 1)) ^ 2 =
              (1 - α) * w / ((1 + α) * p 1) := Real.sq_sqrt (by positivity)
          field_simp
          nlinarith
        have hy2 : y 2 = 0 := by
          by_contra h
          have hy2pos : 0 < y 2 := lt_of_le_of_ne (hy.1 2) (Ne.symm h)
          have := mul_lt_mul_of_pos_right hc2 hy2pos
          nlinarith [htan, hc0, hc1, hpy]
        have hy0' : y 0 = 2 * α * w / ((1 + α) * p 0) := by
          nlinarith [htan, hc0, hc1, hpy, hy2]
        have hy1' : y 1 = (1 - α) * w / ((1 + α) * p 1) := by
          nlinarith [htan, hc0, hc1, hpy, hy2]
        rw [hy0', hy1', hy2]
      · -- Interior regime (including the boundary `w = w*(p)`).
        have hw' : fn29CritWealth α β p ≤ w := le_of_not_gt hc
        rw [fn29Demand_interior hα0 hα1 hβ hp hw'] at htan ⊢
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_fin_one] at htan ⊢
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
        have hy0' : y 0 = α * fn29FullIncome β p w / p 0 := by
          nlinarith [htan, hc0, hc1, hc2, hpy, hWw]
        have hy1' : y 1 = β ^ 2 * p 2 ^ 2 / p 1 ^ 2 := by
          nlinarith [htan, hc0, hc1, hc2, hpy, hWw, hy0']
        have hy2' : y 2 = (1 - α) * fn29FullIncome β p w / p 2 - 2 * β ^ 2 * p 2 / p 1 := by
          nlinarith [htan, hc0, hc1, hc2, hpy, hWw, hy0', hy1']
        rw [hy0', hy1', hy2']
    · -- Zero wealth: both bundles are `0`.
      rw [← hw0, budgetSet_zero_wealth hp, Set.mem_singleton_iff] at hy ⊢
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
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_fin_one, add_zero]
      have hx0 : 0 < 2 * α * w / ((1 + α) * p 0) := by positivity
      have hx1 : 0 < (1 - α) * w / ((1 + α) * p 1) := by positivity
      have hs : Real.sqrt ((1 - α) * w / ((1 + α) * p 1)) =
          ((1 - α) * w / ((1 + α) * p 1)) ^ (1 / (2 : ℝ)) := Real.sqrt_eq_rpow _
      rw [hs, ← Real.rpow_mul hx1.le]
      have e1 : (1 - α) / 2 * (1 - α) = (1 - α) ^ 2 / 2 := by ring
      rw [Real.div_rpow hx0.le (by positivity), Real.div_rpow hx1.le (by positivity),
        Real.mul_rpow (by positivity : 0 ≤ 2 * α) hw0,
        Real.mul_rpow (by positivity : 0 ≤ 1 - α) hw0,
        Real.mul_rpow (by positivity : 0 ≤ 1 + α) hp0.le,
        Real.mul_rpow (by positivity : 0 ≤ 1 + α) hp1.le]
      rw [show (1 - α) * (1 / 2) = (1 - α) / 2 by ring]
      have hw1 : w ^ α * w ^ ((1 - α) / 2) = w ^ ((1 + α) / 2) := by
        rw [← Real.rpow_add hw0]
        congr 1
        ring
      have hα1' : (1 + α) ^ α * (1 + α) ^ ((1 - α) / 2) = (1 + α) ^ ((1 + α) / 2) := by
        rw [← Real.rpow_add h2]
        congr 1
        ring
      have h2α : (2 : ℝ) ^ α * 2 ^ (1 - α) = 2 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        norm_num
      field_simp
      nlinarith [hw1, hα1', h2α]
    · rw [fn29Demand_interior hα0 hα1 hβ hp (le_of_not_ge hc), fn29Indirect, if_neg hc]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_fin_one]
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
      rw [hg, fn29Const, Real.div_rpow hα0.le hp0.le, Real.div_rpow h1.le hp2.le,
        Real.div_rpow (mul_nonneg hα0.le hW.le) hp0.le,
        Real.div_rpow (mul_nonneg h1.le hW.le) hp2.le, Real.mul_rpow hα0.le hW.le,
        Real.mul_rpow h1.le hW.le]
      have hW1 : fn29FullIncome β p w ^ α * fn29FullIncome β p w ^ (1 - α) =
          fn29FullIncome β p w := by
        rw [← Real.rpow_add hW, add_sub_cancel, Real.rpow_one]
      field_simp
      nlinarith [hW1]
  · rw [← hw0, fn29Demand_zero_wealth hα0 hα1 hβ hp, fn29Indirect]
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
  · rw [← fn29IndirectCorner_critWealth hα0 hα1 hβ hp] at hub'
    rw [fn29IndirectCorner] at hub' ⊢
    have hbase0 : 0 < (2 * α ^ α * β ^ (1 - α) * (1 - α) ^ ((1 - α) / 2) /
        (1 + α) ^ ((1 + α) / 2)) := hKc
    have hden0 : 0 < p 0 ^ α * p 1 ^ ((1 - α) / 2) := by positivity
    rw [div_le_iff₀ hden0] at hub' ⊢
    have hpow := (Real.rpow_le_rpow_iff hA0.le hw.le (show 0 < (1 + α) / 2 by positivity)).2
      (by
        have := fn29ExpCorner_rpow hα0 hα1 hβ hp hub
        rw [← hA] at this
        rw [this]
        exact hub')
    exact hpow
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
      t * fn29Hicks fn29α fn29β (fn29p1 t)
        (indirectUtility (fn29Utility fn29α fn29β) fn29p0 fn29w) 0 =
      fn29DwlCV1 t := by
  have hself : expenditure (fn29Utility fn29α fn29β) (fn29p1 t)
      (indirectUtility (fn29Utility fn29α fn29β) (fn29p1 t) fn29w) = fn29w :=
    equation_3_E_1_left (representsOn_utilityPref _ _)
      (fn29Utility_continuousOn fn29α_pos.le fn29α_lt.le)
      (fn29Utility_lns fn29α_pos fn29α_lt fn29β_pos) (fn29p1_pos ht) fn29w_pos.le
  rw [compensatingVariation, hself, fn29_exp_p1_u0 ht, fn29_hicks1_zero ht, fn29DwlCV1, fn29w]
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
      fn29τ2 T * fn29Hicks fn29α fn29β (fn29p2 (fn29τ2 T))
        (indirectUtility (fn29Utility fn29α fn29β) fn29p0 fn29w) 1 =
      fn29DwlCV2 (fn29τ2 T) := by
  have hτ := fn29τ2_pos hT hT'
  have hτ1 : 1 + fn29τ2 T ≠ 0 := by linarith
  have hself : expenditure (fn29Utility fn29α fn29β) (fn29p2 (fn29τ2 T))
      (indirectUtility (fn29Utility fn29α fn29β) (fn29p2 (fn29τ2 T)) fn29w) = fn29w :=
    equation_3_E_1_left (representsOn_utilityPref _ _)
      (fn29Utility_continuousOn fn29α_pos.le fn29α_lt.le)
      (fn29Utility_lns fn29α_pos fn29α_lt fn29β_pos) (fn29p2_pos hτ.le) fn29w_pos.le
  rw [compensatingVariation, hself, fn29_exp_p2_u0 hT hT', fn29_hicks2_one hT hT', fn29DwlCV2,
    fn29w]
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
    have h2 := (h1.const_mul (-(19 / 4 : ℝ))).add_const (19 / 4 - T)
    have h3 : HasDerivAt (fun T => 19 / 4 - T - 19 / 4 * (u T) ^ (1 / 10 : ℝ)) (H T) T := by
      convert h2 using 1
      · funext s
        simp only [fn29DwlEV1T, hu]
        ring
      · simp only [hH]
        field_simp
        ring
    exact h3
  have hH' : HasDerivAt H ((36 / 19 : ℝ)) 0 := by
    have hu0 : u 0 = 1 := by simp [hu]
    have h1 := (fn29_u_hasDerivAt 0).rpow_const (p := -(9 / 10 : ℝ)) (Or.inl (by rw [hu0]; norm_num))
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
    have h1 := (fn29_u_hasDerivAt 0).rpow_const (p := -(1 / 10 : ℝ)) (Or.inl (by rw [hu0]; norm_num))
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
  · -- Linear coefficients differ: choose `ε > 0` small enough to absorb both remainders and
    -- the quadratic gap on `(0, 1)`.
    set ε := (c₂ - c₁) / (4 * (|d₁ - d₂| + 1)) with hε
    have hε0 : 0 < ε := by
      have : 0 < |d₁ - d₂| + 1 := by positivity
      positivity
    have hε1 : ε * (|d₁ - d₂| + 1) = (c₂ - c₁) / 4 := by
      rw [hε]
      field_simp
    filter_upwards [hF'.def hε0, hG'.def hε0, self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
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
      have h1 : |d₁ - d₂| * T ≤ |d₁ - d₂| := by
        have := abs_nonneg (d₁ - d₂)
        nlinarith
      have h2 : |d₁ - d₂| ≤ |d₁ - d₂| + 1 := by linarith
      have h3 : ε * |d₁ - d₂| ≤ ε * (|d₁ - d₂| + 1) :=
        mul_le_mul_of_nonneg_left h2 hε0.le
      have h4 : ε * (|d₁ - d₂| * T) ≤ (c₂ - c₁) / 4 := by
        have := mul_le_mul_of_nonneg_left h1 hε0.le
        linarith
      have hεne : ε ≠ 0 := hε0.ne'
      have : |d₁ - d₂| * T = (ε * (|d₁ - d₂| * T)) / ε := by field_simp
      rw [this]
      exact div_le_div_of_nonneg_right h4 hε0.le |>.trans_eq (by field_simp)
    have hF' := (abs_le.mp hFabs).2
    have hG' := (abs_le.mp hGabs).1
    have hD : d₁ * T ^ 2 - d₂ * T ^ 2 ≤ |d₁ - d₂| * T ^ 2 := by
      have := le_abs_self (d₁ - d₂)
      nlinarith [sq_nonneg T]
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
deadweight loss measured at the pretax utility `u⁰`: `-CV - τ h_l(p^l, u⁰)`. -/
theorem footnote_3_I_29_cv :
    ∃ δ > 0, ∀ T ∈ Set.Ioo 0 δ,
      0 < fn29τ1 T ∧ 0 < fn29τ2 T ∧
      fn29τ1 T * fn29Demand fn29α fn29β (fn29p1 (fn29τ1 T)) fn29w 0 = T ∧
      fn29τ2 T * fn29Demand fn29α fn29β (fn29p2 (fn29τ2 T)) fn29w 1 = T ∧
      (-compensatingVariation (fn29Utility fn29α fn29β) fn29p0 (fn29p1 (fn29τ1 T)) fn29w -
          fn29τ1 T * fn29Hicks fn29α fn29β (fn29p1 (fn29τ1 T))
            (indirectUtility (fn29Utility fn29α fn29β) fn29p0 fn29w) 0 <
        -compensatingVariation (fn29Utility fn29α fn29β) fn29p0 (fn29p2 (fn29τ2 T)) fn29w -
          fn29τ2 T * fn29Hicks fn29α fn29β (fn29p2 (fn29τ2 T))
            (indirectUtility (fn29Utility fn29α fn29β) fn29p0 fn29w) 1) ∧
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
      fn29τ1 T * fn29Hicks fn29α fn29β (fn29p1 (fn29τ1 T))
        (indirectUtility (fn29Utility fn29α fn29β) fn29p0 fn29w) 0 <
      -compensatingVariation (fn29Utility fn29α fn29β) fn29p0 (fn29p2 (fn29τ2 T)) fn29w -
      fn29τ2 T * fn29Hicks fn29α fn29β (fn29p2 (fn29τ2 T))
        (indirectUtility (fn29Utility fn29α fn29β) fn29p0 fn29w) 1 := by
    rw [fn29_dwl_cv1_eq hτ1.le, fn29_dwl_cv2_eq hT0 hT8, fn29DwlCV1T_eq hT0 hT8,
      fn29DwlCV2T_eq hT0 hT8]
    exact hCV T ⟨hT0, hTδ₁⟩
  refine ⟨hτ1, hτ2, hrev1, hrev2, hdcv, ?_⟩
  rw [fn29_dwl_av1_eq hτ1.le, fn29_dwl_av2_eq hT0 hT8, fn29DwlAV1T_eq hT0 hT8,
    fn29DwlAV2T_eq hT0 hT8]
  exact hAV T ⟨hT0, hTδ₂⟩

end MWG.ClassicalDemand




