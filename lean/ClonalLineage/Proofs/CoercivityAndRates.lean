/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import ClonalLineage.Defs.Core
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time-Grid Bounds, `H⁻¹`-Coercivity, Sibling Mixture Lemma, & Fourier–Galerkin Rates

Unconditional pure-Mathlib proofs of Theorem 6(i),(iii), Section 7.1 eigenvalue
ill-conditioning, Lemmas 8.1 and 8.2, and Theorem 7(i)–(iii).
-/

public section

noncomputable section

namespace ClonalLineage

/-- **Theorem 6(i),(iii) & Section 7.1 (Time-Grid `Θ(Δ^a)`, Complete-Trajectory Exponent, & `Θ(|k|⁻²)` Decay).** -/
theorem thm_6_time_grid_and_girsanov_rates_proved :
    (∀ (x η Δ a t_i : ℝ) (χ χ' : ℝ → ℝ),
      0 < Δ → χ 0 = 0 → χ 1 = 0 →
      (∀ u, HasDerivAt χ (χ' u) u) →
      let Φ : ℝ → ℝ := fun t => x + η * Δ ^ (a + 1) * χ ((t - t_i) / Δ)
      Φ t_i = x ∧ Φ (t_i + Δ) = x ∧
      ∀ t, HasDerivAt Φ (η * Δ ^ a * χ' ((t - t_i) / Δ)) t) ∧
    (∀ (a h Δ : ℝ), 0 < a → a ≤ 1 → 0 < h → h ≤ Δ → Δ ≤ 1 →
      h ^ a + h ≤ 2 * Δ ^ a) ∧
    (∀ (x b D r : ℝ),
      (Complex.exp (-Complex.I * (x : ℂ)) *
        (Complex.I * (b : ℂ) * Complex.exp (Complex.I * (x : ℂ)) -
          ((D / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (x : ℂ)) +
          (r : ℂ) * Complex.exp (Complex.I * (x : ℂ)))).im = b) ∧
    (∀ (s d n c₀ : ℝ), 0 < s → 0 ≤ d → 1 ≤ n → 0 < c₀ →
      let h := c₀ * n ^ (-(1 / (2 * s + d + 1)))
      n * h ^ (2 * s + d + 1) = c₀ ^ (2 * s + d + 1) ∧
      h ^ s = c₀ ^ s * n ^ (-(s / (2 * s + d + 1)))) ∧
    (∀ (B D0 T kSq : ℝ), 0 < B → 0 < D0 → 0 < T → 1 ≤ kSq →
      2 * B * (1 - Real.exp (-D0 * T)) / (D0 * kSq) ≤ torusPairEig B D0 T kSq ∧
      torusPairEig B D0 T kSq ≤ 2 * B / (D0 * kSq)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x η Δ a t_i χ χ' hΔ hχ0 hχ1 hχd
    dsimp only
    have hΔne : Δ ≠ 0 := ne_of_gt hΔ
    refine ⟨?_, ?_, ?_⟩
    · simp [hχ0]
    · have h1 : (t_i + Δ - t_i) / Δ = 1 := by field_simp [hΔne]; ring
      rw [h1, hχ1]; ring
    · intro t
      have hlin : HasDerivAt (fun s : ℝ => (s - t_i) / Δ) (1 / Δ) t := by
        simpa using ((hasDerivAt_id t).sub_const t_i).div_const Δ
      have hcomp : HasDerivAt (fun s : ℝ => χ ((s - t_i) / Δ))
          (χ' ((t - t_i) / Δ) * (1 / Δ)) t :=
        (hχd ((t - t_i) / Δ)).comp t hlin
      have hmul := (hcomp.const_mul (η * Δ ^ (a + 1))).const_add x
      convert hmul using 1
      rw [Real.rpow_add hΔ, Real.rpow_one]
      field_simp [hΔne]
  · intro a h Δ ha ha1 hh hle hΔ1
    have h1 : h ^ a ≤ Δ ^ a := Real.rpow_le_rpow (le_of_lt hh) hle (le_of_lt ha)
    have h2 : h ≤ Δ ^ a := by
      have h3 : Δ ≤ Δ ^ a := by
        have := Real.rpow_le_rpow_of_exponent_ge (lt_of_lt_of_le hh hle) hΔ1 ha1
        simpa using this
      linarith
    linarith
  · intro x b D r
    have hcancel :
        Complex.exp (-Complex.I * (x : ℂ)) * Complex.exp (Complex.I * (x : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have h0 : -Complex.I * (x : ℂ) + Complex.I * (x : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero]
    have hrew :
        Complex.exp (-Complex.I * (x : ℂ)) *
          (Complex.I * (b : ℂ) * Complex.exp (Complex.I * (x : ℂ)) -
            ((D / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (x : ℂ)) +
            (r : ℂ) * Complex.exp (Complex.I * (x : ℂ))) =
          Complex.I * (b : ℂ) - ((D / 2 : ℝ) : ℂ) + (r : ℂ) := by
      calc
        Complex.exp (-Complex.I * (x : ℂ)) *
            (Complex.I * (b : ℂ) * Complex.exp (Complex.I * (x : ℂ)) -
              ((D / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (x : ℂ)) +
              (r : ℂ) * Complex.exp (Complex.I * (x : ℂ)))
            = (Complex.I * (b : ℂ) - ((D / 2 : ℝ) : ℂ) + (r : ℂ)) *
                (Complex.exp (-Complex.I * (x : ℂ)) * Complex.exp (Complex.I * (x : ℂ))) := by
              ring
        _ = (Complex.I * (b : ℂ) - ((D / 2 : ℝ) : ℂ) + (r : ℂ)) * 1 := by rw [hcancel]
        _ = Complex.I * (b : ℂ) - ((D / 2 : ℝ) : ℂ) + (r : ℂ) := mul_one _
    rw [hrew]
    simp
  · intro s d n c₀ hs hd hn hc₀
    dsimp only
    have hn_pos : 0 < n := by linarith
    have hden_pos : 0 < 2 * s + d + 1 := by linarith
    have hden_ne : 2 * s + d + 1 ≠ 0 := ne_of_gt hden_pos
    refine ⟨?_, ?_⟩
    · rw [Real.mul_rpow (le_of_lt hc₀) (Real.rpow_nonneg (le_of_lt hn_pos) _),
        ← Real.rpow_mul (le_of_lt hn_pos)]
      have hexp : -(1 / (2 * s + d + 1)) * (2 * s + d + 1) = -1 := by
        field_simp [hden_ne]
      rw [hexp, Real.rpow_neg_one]
      have hn_ne : n ≠ 0 := ne_of_gt hn_pos
      field_simp [hn_ne]
    · rw [Real.mul_rpow (le_of_lt hc₀) (Real.rpow_nonneg (le_of_lt hn_pos) _),
        ← Real.rpow_mul (le_of_lt hn_pos)]
      congr 2
      field_simp [hden_ne]
  · intro B D0 T kSq hB hD0 hT hkSq
    unfold torusPairEig
    have hk_ne : kSq ≠ 0 := by linarith
    rw [ite_eq_right hk_ne]
    have hden : 0 < D0 * kSq := by positivity
    refine ⟨?_, ?_⟩
    · refine div_le_div_of_nonneg_right ?_ (le_of_lt hden)
      have hexp : Real.exp (-D0 * kSq * T) ≤ Real.exp (-D0 * T) := by
        apply Real.exp_le_exp.2
        have hdt : 0 < D0 * T := mul_pos hD0 hT
        nlinarith
      nlinarith
    · refine div_le_div_of_nonneg_right ?_ (le_of_lt hden)
      have hexp : 0 ≤ Real.exp (-D0 * kSq * T) := le_of_lt (Real.exp_pos _)
      nlinarith

/-- **Lemma 8.1 (`H⁻¹`-Coercivity Averaging, Exponential Energy Grönwall, & Torus Spectrum, eqs. 21–22).** -/
theorem lem_8_1_h_minus_1_coercivity_and_energy_core_proved :
    (∀ (t C : ℝ) (y y' E : ℝ → ℝ),
      0 < t → 0 ≤ C →
      (∀ τ ∈ Set.Icc 0 t, HasDerivAt y (y' τ) τ) →
      ContinuousOn y' (Set.Icc 0 t) → ContinuousOn E (Set.Icc 0 t) →
      (∀ τ ∈ Set.Icc 0 t, 0 ≤ E τ ∧ y τ ≤ E τ ∧ |y' τ| ≤ C * E τ) →
      y 0 ≤ (t⁻¹ + C) * ∫ τ in (0 : ℝ)..t, E τ) ∧
    (∀ (t c₁ C : ℝ) (y y' E F : ℝ → ℝ),
      0 ≤ t → 0 < c₁ → 0 ≤ C → 0 ≤ y t →
      (∀ τ ∈ Set.Icc 0 t, HasDerivAt y (y' τ) τ) →
      ContinuousOn y' (Set.Icc 0 t) →
      ContinuousOn E (Set.Icc 0 t) → ContinuousOn F (Set.Icc 0 t) →
      (∀ τ ∈ Set.Icc 0 t, 0 ≤ E τ ∧ 0 ≤ F τ ∧ y' τ ≤ -c₁ * E τ + C * y τ + C * F τ) →
      ∫ τ in (0 : ℝ)..t, E τ ≤
        (Real.exp (C * t) / c₁) * (y 0 + C * ∫ τ in (0 : ℝ)..t, F τ)) ∧
    (∀ (B D0 T : ℝ), 0 < B → 0 < D0 → 0 < T →
      ∃ lam0 lam1 : ℝ, 0 < lam0 ∧ lam0 ≤ lam1 ∧
        ∀ kSq : ℝ, kSq = 0 ∨ 1 ≤ kSq →
          lam0 * (1 + kSq)⁻¹ ≤ torusPairEig B D0 T kSq ∧
          torusPairEig B D0 T kSq ≤ lam1 * (1 + kSq)⁻¹) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t C y y' E ht hC hy_d hy'_c hE_c hbound
    have hE_int : IntervalIntegrable E MeasureTheory.volume 0 t :=
      hE_c.intervalIntegrable_of_Icc (le_of_lt ht)
    have hy'_int : IntervalIntegrable y' MeasureTheory.volume 0 t :=
      hy'_c.intervalIntegrable_of_Icc (le_of_lt ht)
    -- For every v ∈ [0, t], y 0 ≤ E v + C * ∫_0^t E
    have hpt : ∀ v ∈ Set.Icc (0 : ℝ) t,
        y 0 ≤ E v + C * ∫ τ in (0 : ℝ)..t, E τ := by
      intro v hv
      have hsub : Set.Icc (0 : ℝ) v ⊆ Set.Icc 0 t := Set.Icc_subset_Icc le_rfl hv.2
      have hftc : ∫ τ in (0 : ℝ)..v, y' τ = y v - y 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun τ hτ => hy_d τ (hsub (by simpa [Set.uIcc_of_le hv.1] using hτ)))
          (hy'_int.mono_set (by simp [Set.uIcc_of_le hv.1, Set.uIcc_of_le (le_of_lt ht), hsub]))
      have hy'_v : IntervalIntegrable (fun τ => -y' τ) MeasureTheory.volume 0 v :=
        (hy'_int.mono_set (by simp [Set.uIcc_of_le hv.1, Set.uIcc_of_le (le_of_lt ht), hsub])).neg
      have hCE_v : IntervalIntegrable (fun τ => C * E τ) MeasureTheory.volume 0 v :=
        (hE_int.mono_set (by simp [Set.uIcc_of_le hv.1, Set.uIcc_of_le (le_of_lt ht), hsub])).const_mul C
      have h1 : y 0 - y v ≤ C * ∫ τ in (0 : ℝ)..v, E τ := by
        have hneg : ∫ τ in (0 : ℝ)..v, (-y' τ) = y 0 - y v := by
          rw [intervalIntegral.integral_neg, hftc]; ring
        rw [← hneg, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hv.1 hy'_v hCE_v fun τ hτ => ?_
        have hτt := hsub hτ
        have habs := (hbound τ hτt).2.2
        linarith [(abs_le.1 habs).1]
      have h2 : ∫ τ in (0 : ℝ)..v, E τ ≤ ∫ τ in (0 : ℝ)..t, E τ := by
        have hsub2 : Set.Icc v t ⊆ Set.Icc 0 t := Set.Icc_subset_Icc hv.1 le_rfl
        have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
          ((hE_c.mono hsub).intervalIntegrable_of_Icc hv.1)
          ((hE_c.mono hsub2).intervalIntegrable_of_Icc hv.2)
        have htail : 0 ≤ ∫ τ in v..t, E τ :=
          intervalIntegral.integral_nonneg hv.2 fun τ hτ => (hbound τ (hsub2 hτ)).1
        linarith
      have h3 : y v ≤ E v := (hbound v hv).2.1
      nlinarith
    have hint_lhs : ∫ _ in (0 : ℝ)..t, y 0 = t * y 0 := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
    have hint_rhs :
        ∫ v in (0 : ℝ)..t, (E v + C * ∫ τ in (0 : ℝ)..t, E τ) =
          (1 + t * C) * ∫ τ in (0 : ℝ)..t, E τ := by
      rw [intervalIntegral.integral_add hE_int intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hmono : t * y 0 ≤ (1 + t * C) * ∫ τ in (0 : ℝ)..t, E τ := by
      rw [← hint_lhs, ← hint_rhs]
      exact intervalIntegral.integral_mono_on (le_of_lt ht)
        intervalIntegrable_const (hE_int.add intervalIntegrable_const) hpt
    have ht_ne : t ≠ 0 := ne_of_gt ht
    have hdiv : y 0 ≤ ((1 + t * C) / t) * ∫ τ in (0 : ℝ)..t, E τ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ht]
      linarith
    have hcoeff : (1 + t * C) / t = t⁻¹ + C := by field_simp [ht_ne]
    rwa [hcoeff] at hdiv
  · intro t c₁ C y y' E F ht hc₁ hC hyt hy_d hy'_c hE_c hF_c hbound
    -- Multiply y' - C y ≤ -c₁ E + C F by e^{-C τ}
    let w : ℝ → ℝ := fun τ => Real.exp (-C * τ) * y τ
    let w' : ℝ → ℝ := fun τ => Real.exp (-C * τ) * (y' τ - C * y τ)
    have hw_d : ∀ τ ∈ Set.Icc (0 : ℝ) t, HasDerivAt w (w' τ) τ := by
      intro τ hτ
      have hexp : HasDerivAt (fun s => Real.exp (-C * s)) (Real.exp (-C * τ) * (-C)) τ := by
        have hlin : HasDerivAt (fun s => -C * s) (-C) τ := by
          simpa using (hasDerivAt_id τ).const_mul (-C)
        exact hlin.exp
      have hmul := hexp.mul (hy_d τ hτ)
      convert hmul using 1
      dsimp only [w']; ring
    have hy_c : ContinuousOn y (Set.Icc 0 t) :=
      fun τ hτ => (hy_d τ hτ).continuousAt.continuousWithinAt
    have hexp_c : ContinuousOn (fun τ => Real.exp (-C * τ)) (Set.Icc 0 t) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hw'_c : ContinuousOn w' (Set.Icc 0 t) :=
      hexp_c.mul (hy'_c.sub (continuousOn_const.mul hy_c))
    have hftc : ∫ τ in (0 : ℝ)..t, w' τ = w t - w 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ hτ => hw_d τ (by simpa [Set.uIcc_of_le ht] using hτ))
        (hw'_c.intervalIntegrable_of_Icc ht)
    have hE_int : IntervalIntegrable E MeasureTheory.volume 0 t := hE_c.intervalIntegrable_of_Icc ht
    have hF_int : IntervalIntegrable F MeasureTheory.volume 0 t := hF_c.intervalIntegrable_of_Icc ht
    have hbound_int :
        w t - w 0 ≤
          ∫ τ in (0 : ℝ)..t, (-c₁ * Real.exp (-C * t) * E τ + C * F τ) := by
      rw [← hftc]
      refine intervalIntegral.integral_mono_on ht (hw'_c.intervalIntegrable_of_Icc ht)
        ((hE_int.const_mul _).add (hF_int.const_mul _)) fun τ hτ => ?_
      have h1 := (hbound τ hτ).2.2
      have hE0 := (hbound τ hτ).1
      have hF0 := (hbound τ hτ).2.1
      have he_pos : 0 < Real.exp (-C * τ) := Real.exp_pos _
      have he_le1 : Real.exp (-C * τ) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [hτ.1]
      have he_ge : Real.exp (-C * t) ≤ Real.exp (-C * τ) := by
        apply Real.exp_le_exp.2; nlinarith [hτ.2]
      have hstep1 : w' τ ≤ Real.exp (-C * τ) * (-c₁ * E τ + C * F τ) := by
        dsimp only [w']
        exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt he_pos)
      have hstep2 : Real.exp (-C * τ) * (-c₁ * E τ) ≤ -c₁ * Real.exp (-C * t) * E τ := by
        nlinarith [mul_le_mul_of_nonneg_right he_ge (mul_nonneg (le_of_lt hc₁) hE0)]
      have hstep3 : Real.exp (-C * τ) * (C * F τ) ≤ C * F τ := by
        nlinarith [mul_le_mul_of_nonneg_right he_le1 (mul_nonneg hC hF0)]
      linarith
    rw [intervalIntegral.integral_add (hE_int.const_mul _) (hF_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hbound_int
    have hwt0 : 0 ≤ w t := mul_nonneg (le_of_lt (Real.exp_pos _)) hyt
    have hw0 : w 0 = y 0 := by simp [w]
    have hkey : c₁ * Real.exp (-C * t) * ∫ τ in (0 : ℝ)..t, E τ ≤
        y 0 + C * ∫ τ in (0 : ℝ)..t, F τ := by
      linarith
    have hmul_pos : 0 < c₁ * Real.exp (-C * t) := mul_pos hc₁ (Real.exp_pos _)
    have hdiv : ∫ τ in (0 : ℝ)..t, E τ ≤
        (y 0 + C * ∫ τ in (0 : ℝ)..t, F τ) / (c₁ * Real.exp (-C * t)) :=
      (le_div_iff₀' hmul_pos).2 hkey
    have hrew : (y 0 + C * ∫ τ in (0 : ℝ)..t, F τ) / (c₁ * Real.exp (-C * t)) =
        (Real.exp (C * t) / c₁) * (y 0 + C * ∫ τ in (0 : ℝ)..t, F τ) := by
      rw [show -C * t = -(C * t) by ring, Real.exp_neg]
      field_simp [ne_of_gt hc₁, ne_of_gt (Real.exp_pos (C * t))]
    rwa [hrew] at hdiv
  · intro B D0 T hB hD0 hT
    let c0 := min (2 * B * T) (2 * B * (1 - Real.exp (-D0 * T)) / D0)
    let c1 := max (2 * B * T) (4 * B / D0)
    have h1m_pos : 0 < 1 - Real.exp (-D0 * T) := by
      have : Real.exp (-D0 * T) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
      linarith
    have hc0_pos : 0 < c0 := lt_min (by positivity) (by positivity)
    have hc0_le_c1 : c0 ≤ c1 := by
      calc c0 ≤ 2 * B * T := min_le_left _ _
        _ ≤ c1 := le_max_left _ _
    refine ⟨c0, c1, hc0_pos, hc0_le_c1, ?_⟩
    intro kSq hk
    rcases hk with rfl | hk1
    · unfold torusPairEig
      rw [ite_eq_left rfl]
      simp only [add_zero, inv_one, mul_one]
      exact ⟨min_le_left _ _, le_max_left _ _⟩
    · unfold torusPairEig
      have hk_ne : kSq ≠ 0 := by linarith
      rw [ite_eq_right hk_ne]
      have hk_pos : 0 < kSq := by linarith
      have h1k_pos : 0 < 1 + kSq := by linarith
      have h1k_le : 1 + kSq ≤ 2 * kSq := by linarith
      refine ⟨?_, ?_⟩
      · have hstep1 : c0 ≤ 2 * B * (1 - Real.exp (-D0 * T)) / D0 := min_le_right _ _
        have hexp : Real.exp (-D0 * kSq * T) ≤ Real.exp (-D0 * T) := by
          apply Real.exp_le_exp.2
          have hdt : 0 < D0 * T := mul_pos hD0 hT
          nlinarith
        have hstep2 : (1 + kSq)⁻¹ ≤ kSq⁻¹ :=
          inv_anti₀ hk_pos (by linarith)
        have hstep3 : c0 * (1 + kSq)⁻¹ ≤ (2 * B * (1 - Real.exp (-D0 * T)) / D0) * kSq⁻¹ :=
          mul_le_mul hstep1 hstep2 (by positivity) (by positivity)
        have hstep4 : (2 * B * (1 - Real.exp (-D0 * T)) / D0) * kSq⁻¹ =
            2 * B * (1 - Real.exp (-D0 * T)) / (D0 * kSq) := by
          field_simp [ne_of_gt hD0, ne_of_gt hk_pos]
        have hstep5 : 2 * B * (1 - Real.exp (-D0 * T)) / (D0 * kSq) ≤
            2 * B * (1 - Real.exp (-D0 * kSq * T)) / (D0 * kSq) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          nlinarith
        linarith
      · have hstep1 : 4 * B / D0 ≤ c1 := le_max_right _ _
        have hstep2 : 2 * B * (1 - Real.exp (-D0 * kSq * T)) / (D0 * kSq) ≤ 2 * B / (D0 * kSq) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          nlinarith [Real.exp_pos (-D0 * kSq * T)]
        have hstep3 : 2 * B / (D0 * kSq) ≤ (4 * B / D0) * (1 + kSq)⁻¹ := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) h1k_pos]
          have hrew : (4 * B / D0) * (D0 * kSq) = 4 * B * kSq := by field_simp [ne_of_gt hD0]
          nlinarith
        have hstep4 : (4 * B / D0) * (1 + kSq)⁻¹ ≤ c1 * (1 + kSq)⁻¹ :=
          mul_le_mul_of_nonneg_right hstep1 (by positivity)
        linarith

/-- **Lemma 8.2 (Sibling-Age-Integrated Gaussian Mixture Kernel & Yule `1/L` Tail Core).** -/
theorem lem_8_2_sibling_mixture_and_yule_tail_core_proved :
    (∀ (r y x : ℝ),
      (0 < r → r ≤ 1 → Real.exp (-(y ^ 2) / (2 * (1 - r / 2))) ≤ Real.exp (-(y ^ 2) / 2)) ∧
      ((2 / 3 : ℝ) ≤ r → r ≤ 3 / 4 →
        Real.exp (-(4 * y ^ 2 / 5)) * Real.exp (-(3 * x ^ 2 / 8)) ≤
          Real.exp (-(y ^ 2) / (2 * (1 - r / 2))) * Real.exp (-(x ^ 2) / (4 * r)))) ∧
    (∀ a : ℝ, 0 ≤ a →
      ∫ u in Set.Ioi a, Real.exp (-(u ^ 2)) ≤
        (Real.sqrt Real.pi / 2) * Real.exp (-(a ^ 2))) ∧
    (∀ x : ℝ,
      |x| * ∫ r in Set.Ioc (0 : ℝ) 1,
          r ^ (-(3 / 2 : ℝ)) * Real.exp (-(x ^ 2) / (4 * r)) ≤
        2 * Real.sqrt Real.pi * Real.exp (-(x ^ 2) / 4)) ∧
    (∀ y x : ℝ,
      (Real.exp (-(y ^ 2) / 2 - x ^ 2 / 4)) ^ 2 /
          Real.exp (-(4 * y ^ 2 / 5) - 3 * x ^ 2 / 8) =
        Real.exp (-(y ^ 2) / 5 - x ^ 2 / 8)) ∧
    (∀ (Y_prev M : ℝ),
      (1 + (Y_prev + M)) * M * (M - 1) =
        (1 + Y_prev) * M * (M - 1) + M * (M - 1) * (M - 2) + 2 * M * (M - 1)) ∧
    (∀ (C t : ℝ), 0 ≤ t → ∫ v in (0 : ℝ)..t, (C * v ^ 2) * (v ^ 2)⁻¹ = C * t) := by
  have hmills : ∀ a : ℝ, 0 ≤ a →
      ∫ u in Set.Ioi a, Real.exp (-(u ^ 2)) ≤
        (Real.sqrt Real.pi / 2) * Real.exp (-(a ^ 2)) := by
    intro a ha
    have hshift :
        ∫ u in Set.Ioi a, Real.exp (-(u ^ 2)) =
          ∫ s in Set.Ioi (0 : ℝ), Real.exp (-((a + s) ^ 2)) := by
      have himg : (fun s : ℝ => a + s) '' Set.Ioi (0 : ℝ) = Set.Ioi a := by
        ext u; constructor
        · rintro ⟨s, hs, rfl⟩; rw [Set.mem_Ioi] at hs ⊢; linarith
        · intro hu; refine ⟨u - a, ?_, by ring⟩; rw [Set.mem_Ioi] at hu ⊢; linarith
      have hd : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ => a + t) 1 (Set.Ioi 0) s := by
        intro s _
        have h1 : HasDerivAt (fun t : ℝ => a + t) 1 s := by
          simpa using (hasDerivAt_id s).const_add a
        exact h1.hasDerivWithinAt
      have hinj : Set.InjOn (fun s : ℝ => a + s) (Set.Ioi 0) :=
        fun s _ t _ h => by linarith
      rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj]
      simp
    rw [hshift]
    have hint_g : MeasureTheory.IntegrableOn (fun s : ℝ => Real.exp (-(s ^ 2))) (Set.Ioi (0 : ℝ)) :=
      (integrable_exp_neg_mul_sq zero_lt_one).integrableOn.congr_fun (fun s _ => by simp)
        measurableSet_Ioi
    have hint_dom : MeasureTheory.IntegrableOn
        (fun s : ℝ => Real.exp (-(a ^ 2)) * Real.exp (-(s ^ 2))) (Set.Ioi (0 : ℝ)) :=
      hint_g.const_mul _
    have hint_lhs : MeasureTheory.IntegrableOn
        (fun s : ℝ => Real.exp (-((a + s) ^ 2))) (Set.Ioi (0 : ℝ)) := by
      refine hint_dom.mono' (by fun_prop) ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _)), ← Real.exp_add]
      apply Real.exp_le_exp.2
      have hs0 : 0 < s := hs
      nlinarith
    have hle :
        ∫ s in Set.Ioi (0 : ℝ), Real.exp (-((a + s) ^ 2)) ≤
          ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(a ^ 2)) * Real.exp (-(s ^ 2)) := by
      refine MeasureTheory.setIntegral_mono_on hint_lhs hint_dom measurableSet_Ioi fun s hs => ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have hs0 : 0 < s := hs
      nlinarith
    have hg0 : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(s ^ 2)) = Real.sqrt Real.pi / 2 := by
      have h := integral_gaussian_Ioi (1 : ℝ)
      simpa using h
    rw [MeasureTheory.integral_const_mul, hg0] at hle
    linarith
  refine ⟨?_, hmills, ?_, ?_, ?_, ?_⟩
  · intro r y x
    refine ⟨?_, ?_⟩
    · intro hr0 hr1
      apply Real.exp_le_exp.2
      have hden : 0 < 2 * (1 - r / 2) := by linarith
      have hden_le : 2 * (1 - r / 2) ≤ 2 := by linarith
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg y) hden hden_le
    · intro hr1 hr2
      refine mul_le_mul ?_ ?_ (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
      · apply Real.exp_le_exp.2
        have hden : 0 < 2 * (1 - r / 2) := by linarith
        rw [neg_div, neg_le_neg_iff]
        rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 5)]
        nlinarith [sq_nonneg y]
      · apply Real.exp_le_exp.2
        have hden : 0 < 4 * r := by linarith
        rw [neg_div, neg_le_neg_iff]
        rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 8)]
        nlinarith [sq_nonneg x]
  · intro x
    by_cases hx : x = 0
    · subst hx
      simp only [abs_zero, zero_mul]
      positivity
    · let a := |x| / 2
      have ha : 0 < a := div_pos (abs_pos.2 hx) (by norm_num)
      have ha2 : x ^ 2 / 4 = a ^ 2 := by
        dsimp only [a]
        rw [div_pow, sq_abs]
        norm_num
      -- Change of variable r = φ(u) = a² / u² on Ioi a → Ioo 0 1
      let φ : ℝ → ℝ := fun u => a ^ 2 / u ^ 2
      let φ' : ℝ → ℝ := fun u => -(2 * a ^ 2 / u ^ 3)
      have hφ_deriv : ∀ u ∈ Set.Ioi a, HasDerivWithinAt φ (φ' u) (Set.Ioi a) u := by
        intro u hu
        have hu_pos : 0 < u := lt_trans ha hu
        have hu_ne : u ≠ 0 := ne_of_gt hu_pos
        have hd : HasDerivAt φ (φ' u) u := by
          have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
          have h2 := (hasDerivAt_const u (a ^ 2)).div h1 (pow_ne_zero 2 hu_ne)
          convert h2 using 1
          dsimp only [φ']
          field_simp [hu_ne]
          ring
        exact hd.hasDerivWithinAt
      have hφ_inj : Set.InjOn φ (Set.Ioi a) := by
        intro u hu v hv huv
        have hu_pos : 0 < u := lt_trans ha hu
        have hv_pos : 0 < v := lt_trans ha hv
        dsimp only [φ] at huv
        have hsq : u ^ 2 = v ^ 2 := by
          have ha2_ne : a ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt ha)
          have hu2_ne : u ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hu_pos)
          have hv2_ne : v ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hv_pos)
          field_simp [hu2_ne, hv2_ne] at huv
          nlinarith
        nlinarith [sq_eq_sq₀ (le_of_lt hu_pos) (le_of_lt hv_pos)]
      have hφ_img : φ '' Set.Ioi a = Set.Ioo (0 : ℝ) 1 := by
        ext r
        constructor
        · rintro ⟨u, hu, rfl⟩
          have hu_gt : a < u := hu
          have hu_pos : 0 < u := lt_trans ha hu_gt
          refine ⟨by positivity, ?_⟩
          rw [div_lt_one (by positivity)]
          nlinarith
        · rintro ⟨hr0, hr1⟩
          refine ⟨a / Real.sqrt r, ?_, ?_⟩
          · rw [Set.mem_Ioi, lt_div_iff₀ (Real.sqrt_pos.2 hr0)]
            have hsr : Real.sqrt r < 1 := by
              rw [Real.sqrt_lt' one_pos]; linarith
            nlinarith
          · dsimp only [φ]
            have hsq : (a / Real.sqrt r) ^ 2 = a ^ 2 / r := by
              rw [div_pow, Real.sq_sqrt (le_of_lt hr0)]
            rw [hsq]
            field_simp [ne_of_gt ha, ne_of_gt hr0]
      let g : ℝ → ℝ := fun r => r ^ (-(3 / 2 : ℝ)) * Real.exp (-(x ^ 2) / (4 * r))
      have hIoc_eq : ∫ r in Set.Ioc (0 : ℝ) 1, g r = ∫ r in Set.Ioo (0 : ℝ) 1, g r :=
        MeasureTheory.integral_Ioc_eq_integral_Ioo
      rw [hIoc_eq, ← hφ_img,
        MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj g]
      have hintegrand : Set.EqOn (fun u => |φ' u| • g (φ u))
          (fun u => (2 / a) * Real.exp (-(u ^ 2))) (Set.Ioi a) := by
        intro u hu
        have hu_pos : 0 < u := lt_trans ha hu
        have hu_ne : u ≠ 0 := ne_of_gt hu_pos
        have ha_ne : a ≠ 0 := ne_of_gt ha
        have habs : |φ' u| = 2 * a ^ 2 / u ^ 3 := by
          dsimp only [φ']
          rw [abs_neg, abs_of_pos (by positivity)]
        have hpow : (φ u) ^ (-(3 / 2 : ℝ)) = u ^ 3 / a ^ 3 := by
          dsimp only [φ]
          have hdiv : a ^ 2 / u ^ 2 = (a / u) ^ 2 := (div_pow a u 2).symm
          rw [hdiv, ← Real.rpow_natCast (a / u) 2, ← Real.rpow_mul (by positivity)]
          have hexp : ((2 : ℕ) : ℝ) * -(3 / 2 : ℝ) = -((3 : ℕ) : ℝ) := by norm_num
          rw [hexp, Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow, inv_div]
        have hexp_arg : -(x ^ 2) / (4 * φ u) = -(u ^ 2) := by
          dsimp only [φ]
          have hx2 : x ^ 2 = 4 * a ^ 2 := by linarith
          rw [hx2]
          field_simp [ha_ne, hu_ne]
        simp only [smul_eq_mul, g, habs, hpow, hexp_arg]
        field_simp [ha_ne, hu_ne]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hintegrand,
        MeasureTheory.integral_const_mul]
      have hx_eq : |x| * (2 / a) = 4 := by
        dsimp only [a]
        field_simp [ne_of_gt (abs_pos.2 hx)]
        norm_num
      have hrew : |x| * ((2 / a) * ∫ u in Set.Ioi a, Real.exp (-(u ^ 2))) =
          4 * ∫ u in Set.Ioi a, Real.exp (-(u ^ 2)) := by
        rw [← mul_assoc, hx_eq]
      rw [hrew, neg_div, ha2]
      have hm := hmills a (le_of_lt ha)
      linarith
  · intro y x
    rw [← Real.exp_nat_mul, ← Real.exp_sub]
    congr 1
    push_cast
    ring
  · intro Y_prev M
    ring
  · intro C t ht
    have hae : ∀ᵐ v ∂MeasureTheory.volume, v ∈ Set.uIoc (0 : ℝ) t →
        (C * v ^ 2) * (v ^ 2)⁻¹ = C := by
      refine Filter.Eventually.of_forall fun v hv => ?_
      rw [Set.uIoc_of_le ht] at hv
      have hv_ne : v ≠ 0 := ne_of_gt hv.1
      field_simp [hv_ne]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]
    ring

/-- **Theorem 7(i),(ii) (Galerkin Duality, Full-Field & Smooth-Contrast Rate Balancing, eqs. 20, 23–24).** -/
theorem thm_7_galerkin_duality_and_full_field_rates_proved :
    (∀ {E : Type*} [AddCommGroup E]
      (Q Q_hat : E → E → ℝ) (R R_hat L_ell : E → ℝ) (u_N z_N z_hat : E),
      (∀ u x y, Q u (x - y) = Q u x - Q u y) →
      (∀ u x y, Q_hat u (x - y) = Q_hat u x - Q_hat u y) →
      (∀ x y, L_ell (x - y) = L_ell x - L_ell y) →
      (∀ q, Q u_N q = L_ell q) →
      Q u_N z_N = R u_N →
      Q_hat u_N z_hat = R_hat u_N →
      L_ell (z_hat - z_N) =
        ((R_hat u_N - R u_N) - (Q_hat u_N z_N - Q u_N z_N)) -
          (Q_hat u_N (z_hat - z_N) - Q u_N (z_hat - z_N))) ∧
    (∀ (a s d n : ℝ),
      0 < a → a ≤ 1 → 1 ≤ d → d / 2 < s → 1 ≤ n →
      let N := n ^ (1 / (2 * s + 2 * s / a + d + 4))
      let h := N ^ (-(s / a))
      N ^ (-s) = n ^ (-fullFieldExp a s d) ∧
      h ^ a = n ^ (-fullFieldExp a s d) ∧
      N ^ (2 + d / 2) / (Real.sqrt n * h) = n ^ (-fullFieldExp a s d) ∧
      h * N ^ (d / 2) ≤ 1) ∧
    (∀ (a s d n : ℝ),
      0 < a → a ≤ 1 → 1 ≤ d → d + 2 ≤ s → 1 ≤ n →
      let h := n ^ (-(1 / (2 * (a + 1))))
      let N := n ^ (1 / (2 * (a + 1) * (d + 2)))
      let target := n ^ (-minimaxContrastExp a)
      N ^ (-s) ≤ target ∧
      h ^ a = target ∧
      (Real.sqrt n * h)⁻¹ = target ∧
      N ^ (2 + d) / (n * h) ≤ target ∧
      N ^ (2 + d) / Real.sqrt n ≤ target) := by
  refine ⟨?_, ?_, ?_⟩
  · intro E _ Q Q_hat R R_hat L_ell u_N z_N z_hat hQsub hQhsub _ hdual hpop hemp
    rw [← hdual (z_hat - z_N), hQsub u_N z_hat z_N, hQhsub u_N z_hat z_N, hpop, hemp]
    ring
  · intro a s d n ha ha1 hd hs hn
    dsimp only
    have hn_pos : 0 < n := by linarith
    have hs_pos : 0 < s := by linarith
    have hden_pos : 0 < 2 * s + 2 * s / a + d + 4 := by positivity
    have hden_ne : 2 * s + 2 * s / a + d + 4 ≠ 0 := ne_of_gt hden_pos
    have hden2_ne : 2 * s * (a + 1) + a * (d + 4) ≠ 0 := by positivity
    have ha_ne : a ≠ 0 := ne_of_gt ha
    have hN_pos : 0 < n ^ (1 / (2 * s + 2 * s / a + d + 4)) := Real.rpow_pos_of_pos hn_pos _
    have hN_ge1 : 1 ≤ n ^ (1 / (2 * s + 2 * s / a + d + 4)) :=
      Real.one_le_rpow hn (by positivity)
    have h1 : (n ^ (1 / (2 * s + 2 * s / a + d + 4))) ^ (-s) = n ^ (-fullFieldExp a s d) := by
      rw [← Real.rpow_mul (le_of_lt hn_pos)]
      congr 1
      unfold fullFieldExp
      field_simp [ha_ne, hden_ne, hden2_ne]
      ring
    have h2 : ((n ^ (1 / (2 * s + 2 * s / a + d + 4))) ^ (-(s / a))) ^ a =
        n ^ (-fullFieldExp a s d) := by
      rw [← Real.rpow_mul (le_of_lt hN_pos)]
      have hmul : -(s / a) * a = -s := by field_simp [ha_ne]
      rw [hmul]
      exact h1
    have h3 : (n ^ (1 / (2 * s + 2 * s / a + d + 4))) ^ (2 + d / 2) /
        (Real.sqrt n * (n ^ (1 / (2 * s + 2 * s / a + d + 4))) ^ (-(s / a))) =
        n ^ (-fullFieldExp a s d) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hn_pos),
        ← Real.rpow_mul (le_of_lt hn_pos), ← Real.rpow_add hn_pos,
        ← Real.rpow_sub hn_pos]
      congr 1
      unfold fullFieldExp
      field_simp [ha_ne, hden_ne, hden2_ne]
      ring
    have h4 : (n ^ (1 / (2 * s + 2 * s / a + d + 4))) ^ (-(s / a)) *
        (n ^ (1 / (2 * s + 2 * s / a + d + 4))) ^ (d / 2) ≤ 1 := by
      rw [← Real.rpow_add hN_pos]
      have hexp : -(s / a) + d / 2 ≤ 0 := by
        have hsa : s ≤ s / a := by
          rw [le_div_iff₀ ha]
          nlinarith
        linarith
      exact Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 hexp
    exact ⟨h1, h2, h3, h4⟩
  · intro a s d n ha ha1 hd hs hn
    dsimp only
    have hn_pos : 0 < n := by linarith
    have ha1_pos : 0 < a + 1 := by linarith
    have hd2_pos : 0 < d + 2 := by linarith
    have h1 : (n ^ (1 / (2 * (a + 1) * (d + 2)))) ^ (-s) ≤ n ^ (-minimaxContrastExp a) := by
      rw [← Real.rpow_mul (le_of_lt hn_pos)]
      refine Real.rpow_le_rpow_of_exponent_le hn ?_
      unfold minimaxContrastExp
      have hden : 0 < 2 * (a + 1) * (d + 2) := by positivity
      have hden2 : 0 < 2 * (a + 1) := by positivity
      rw [one_div, mul_neg, neg_le_neg_iff, inv_mul_eq_div, div_le_div_iff₀ hden2 hden]
      nlinarith
    have h2 : (n ^ (-(1 / (2 * (a + 1))))) ^ a = n ^ (-minimaxContrastExp a) := by
      rw [← Real.rpow_mul (le_of_lt hn_pos)]
      congr 1
      unfold minimaxContrastExp
      field_simp [ne_of_gt ha1_pos]
    have h3 : (Real.sqrt n * n ^ (-(1 / (2 * (a + 1)))))⁻¹ = n ^ (-minimaxContrastExp a) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos, ← Real.rpow_neg (le_of_lt hn_pos)]
      congr 1
      unfold minimaxContrastExp
      field_simp [ne_of_gt ha1_pos]
      ring
    have h4 : (n ^ (1 / (2 * (a + 1) * (d + 2)))) ^ (2 + d) /
        (n * n ^ (-(1 / (2 * (a + 1))))) ≤ n ^ (-minimaxContrastExp a) := by
      rw [← Real.rpow_mul (le_of_lt hn_pos)]
      have hmul : 1 / (2 * (a + 1) * (d + 2)) * (2 + d) = 1 / (2 * (a + 1)) := by
        field_simp [ne_of_gt ha1_pos, ne_of_gt hd2_pos]; ring
      rw [hmul]
      have hden_eq : n * n ^ (-(1 / (2 * (a + 1)))) = n ^ (1 + -(1 / (2 * (a + 1)))) := by
        rw [Real.rpow_add hn_pos, Real.rpow_one]
      rw [hden_eq, ← Real.rpow_sub hn_pos]
      refine Real.rpow_le_rpow_of_exponent_le hn ?_
      unfold minimaxContrastExp
      have hden2 : 0 < 2 * (a + 1) := by positivity
      have hrew : 1 / (2 * (a + 1)) - (1 + -(1 / (2 * (a + 1)))) = -(2 * a) / (2 * (a + 1)) := by
        field_simp [ne_of_gt ha1_pos]; ring
      rw [hrew, neg_div, neg_le_neg_iff]
      refine div_le_div_of_nonneg_right (by linarith) (le_of_lt hden2)
    have h5 : (n ^ (1 / (2 * (a + 1) * (d + 2)))) ^ (2 + d) / Real.sqrt n ≤
        n ^ (-minimaxContrastExp a) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hn_pos), ← Real.rpow_sub hn_pos]
      refine Real.rpow_le_rpow_of_exponent_le hn ?_
      unfold minimaxContrastExp
      have hrew : 1 / (2 * (a + 1) * (d + 2)) * (2 + d) - 1 / 2 = -(a / (2 * (a + 1))) := by
        field_simp [ne_of_gt ha1_pos, ne_of_gt hd2_pos]; ring
      rw [hrew]
    exact ⟨h1, h2, h3, h4, h5⟩

/-- **Theorem 7(iii) (Exact `S¹` vs `d = 2` vs `d ≥ 3` Minimax Lower-Bound Calibration & Pushforward).** -/
theorem thm_7_minimax_lower_bound_calibration_proved :
    (∀ (a η n : ℝ), 0 < a → 0 < η → 1 ≤ n →
      let ℓ := n ^ (-(1 / (2 * (a + 1))))
      n * (η * ℓ ^ (a + 1)) ^ 2 = η ^ 2 ∧
      η * ℓ ^ a = η * n ^ (-minimaxContrastExp a)) ∧
    (∀ (z t κ : ℝ), 0 < z → z ^ 2 ≤ t →
      min 1 (z ^ 2 / t) + 2 * κ * ∫ r in (0 : ℝ)..t, min 1 (z ^ 2 / r) =
        z ^ 2 / t + 2 * κ * z ^ 2 * (1 + Real.log (t / z ^ 2))) ∧
    (∀ (a η n : ℝ), 0 < a → 0 < η → 16 ≤ n →
      let ℓ₃ := (n * Real.log n) ^ (-(1 / (2 * (a + 1))))
      let ℓ₂ := (n * Real.log (Real.log n)) ^ (-(1 / (2 * (a + 1))))
      η * ℓ₃ ^ a = η * (n * Real.log n) ^ (-minimaxContrastExp a) ∧
      η * ℓ₂ ^ a = η * (n * Real.log (Real.log n)) ^ (-minimaxContrastExp a)) ∧
    (∀ (g g' g'' : ℝ → ℝ),
      g (2 * Real.pi) = g 0 → g' (2 * Real.pi) = g' 0 →
      (∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), HasDerivAt g (g' x) x) →
      (∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), HasDerivAt g' (g'' x) x) →
      ContinuousOn g' (Set.Icc 0 (2 * Real.pi)) →
      ContinuousOn g'' (Set.Icc 0 (2 * Real.pi)) →
      ∫ x in (0 : ℝ)..(2 * Real.pi), g x * g'' x =
        -(∫ x in (0 : ℝ)..(2 * Real.pi), (g' x) ^ 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a η n ha _ hn
    dsimp only
    have hn_pos : 0 < n := by linarith
    have ha1_ne : a + 1 ≠ 0 := by linarith
    refine ⟨?_, ?_⟩
    · rw [mul_pow, ← Real.rpow_mul (le_of_lt hn_pos),
        ← Real.rpow_natCast (n ^ (-(1 / (2 * (a + 1))) * (a + 1))) 2,
        ← Real.rpow_mul (le_of_lt hn_pos)]
      have hexp : -(1 / (2 * (a + 1))) * (a + 1) * (2 : ℕ) = -1 := by
        push_cast; field_simp [ha1_ne]
      rw [hexp, Real.rpow_neg_one]
      have hn_ne : n ≠ 0 := ne_of_gt hn_pos
      field_simp [hn_ne]
    · rw [← Real.rpow_mul (le_of_lt hn_pos)]
      congr 2
      unfold minimaxContrastExp
      field_simp [ha1_ne]
  · intro z t κ hz hzt
    have hz2_pos : 0 < z ^ 2 := sq_pos_of_pos hz
    have ht_pos : 0 < t := lt_of_lt_of_le hz2_pos hzt
    have hmin_t : min (1 : ℝ) (z ^ 2 / t) = z ^ 2 / t :=
      min_eq_right ((div_le_one ht_pos).2 hzt)
    -- Split ∫_0^t into ∫_0^{z²} + ∫_{z²}^t
    have hint1 : IntervalIntegrable (fun r : ℝ => min 1 (z ^ 2 / r)) MeasureTheory.volume 0 (z ^ 2) := by
      have hae : (fun _ : ℝ => (1 : ℝ)) =ᵐ[MeasureTheory.volume.restrict (Set.uIoc 0 (z ^ 2))]
          (fun r : ℝ => min 1 (z ^ 2 / r)) := by
        refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun r hr => ?_
        rw [Set.uIoc_of_le (le_of_lt hz2_pos)] at hr
        exact (min_eq_left ((one_le_div hr.1).2 hr.2)).symm
      exact (intervalIntegrable_const (c := (1 : ℝ))).congr_ae hae
    have hint2 : IntervalIntegrable (fun r : ℝ => min 1 (z ^ 2 / r)) MeasureTheory.volume (z ^ 2) t := by
      have hcont : ContinuousOn (fun r : ℝ => z ^ 2 * r⁻¹) (Set.Icc (z ^ 2) t) := by
        refine continuousOn_const.mul (continuousOn_inv₀.mono fun r hr => ?_)
        exact ne_of_gt (lt_of_lt_of_le hz2_pos hr.1)
      have hae2 : (fun r : ℝ => z ^ 2 * r⁻¹) =ᵐ[MeasureTheory.volume.restrict (Set.uIoc (z ^ 2) t)]
          (fun r : ℝ => min 1 (z ^ 2 / r)) := by
        refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun r hr => ?_
        rw [Set.uIoc_of_le hzt] at hr
        have hr_pos : 0 < r := lt_trans hz2_pos hr.1
        dsimp only
        rw [min_eq_right ((div_le_one hr_pos).2 (le_of_lt hr.1)), div_eq_mul_inv]
      exact (hcont.intervalIntegrable_of_Icc hzt).congr_ae hae2
    have hsplit : ∫ r in (0 : ℝ)..t, min 1 (z ^ 2 / r) =
        (∫ r in (0 : ℝ)..(z ^ 2), min 1 (z ^ 2 / r)) + ∫ r in (z ^ 2)..t, min 1 (z ^ 2 / r) :=
      (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
    have hpart1 : ∫ r in (0 : ℝ)..(z ^ 2), min 1 (z ^ 2 / r) = z ^ 2 := by
      have hae : ∀ᵐ r ∂MeasureTheory.volume, r ∈ Set.uIoc (0 : ℝ) (z ^ 2) →
          min (1 : ℝ) (z ^ 2 / r) = 1 := by
        refine Filter.Eventually.of_forall fun r hr => ?_
        rw [Set.uIoc_of_le (le_of_lt hz2_pos)] at hr
        exact min_eq_left ((one_le_div hr.1).2 hr.2)
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hpart2 : ∫ r in (z ^ 2)..t, min 1 (z ^ 2 / r) = z ^ 2 * Real.log (t / z ^ 2) := by
      have heq : Set.EqOn (fun r : ℝ => min 1 (z ^ 2 / r)) (fun r : ℝ => z ^ 2 * r⁻¹)
          (Set.uIcc (z ^ 2) t) := by
        intro r hr
        rw [Set.uIcc_of_le hzt] at hr
        have hr_pos : 0 < r := lt_of_lt_of_le hz2_pos hr.1
        dsimp only
        rw [min_eq_right ((div_le_one hr_pos).2 hr.1), div_eq_mul_inv]
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul,
        integral_inv_of_pos hz2_pos ht_pos]
    rw [hmin_t, hsplit, hpart1, hpart2]
    ring
  · intro a η n ha _ hn
    dsimp only
    have ha1_ne : a + 1 ≠ 0 := by linarith
    have hn_pos : 0 < n := by linarith
    have hlogn_gt1 : 1 < Real.log n := by
      rw [Real.lt_log_iff_exp_lt hn_pos]
      have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      linarith
    have hloglog_pos : 0 < Real.log (Real.log n) := Real.log_pos hlogn_gt1
    have hprod3 : 0 ≤ n * Real.log n := by positivity
    have hprod2 : 0 ≤ n * Real.log (Real.log n) := by positivity
    refine ⟨?_, ?_⟩
    · rw [← Real.rpow_mul hprod3]
      congr 2; unfold minimaxContrastExp; field_simp [ha1_ne]
    · rw [← Real.rpow_mul hprod2]
      congr 2; unfold minimaxContrastExp; field_simp [ha1_ne]
  · intro g g' g'' hg_per hg'_per hg_d hg'_d hg'_c hg''_c
    have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x hx => hg_d x (by simpa [Set.uIcc_of_le h2pi] using hx))
      (fun x hx => hg'_d x (by simpa [Set.uIcc_of_le h2pi] using hx))
      (hg'_c.intervalIntegrable_of_Icc h2pi)
      (hg''_c.intervalIntegrable_of_Icc h2pi)
    rw [hg_per, hg'_per, sub_self, zero_sub] at hibp
    simpa [sq] using hibp

end ClonalLineage

end
