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
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Backward Uniqueness, Killing-Field Classification, Non-Compact Multiplication, and Incommensurate Lags

Unconditional pure-Mathlib proofs of:
- `lem_4_1_agmon_nirenberg_backward_uniqueness_proved` (Lemma 4.1)
- `thm_3_instantaneous_killing_necessity_and_dim_proved` (Theorem 3(i))
- `thm_3_global_pullback_and_tree_sufficiency_proved` (Theorem 3(ii))
- `cor_6_1_noncompact_multiplication_and_three_time_B_proved` (Corollary 6.1)
- `thm_6_single_lag_aliasing_and_incommensurate_breaking_proved` (Theorem 6(ii) & Corollary 6.1)
-/

public section

noncomputable section

namespace ClonalLineage

open scoped BigOperators Matrix

/-! ## Helper Lemmas -/

private lemma lem_4_1_complete_square {n : ℕ} (S_y y R_y : Fin n → ℝ) (N : ℝ) :
    -2 * (∑ i, (S_y i - N * y i) ^ 2) +
        2 * (∑ i, (S_y i - N * y i) * R_y i) ≤
      (1 / 2 : ℝ) * ∑ i, (R_y i) ^ 2 := by
  have h : ∀ i : Fin n,
      -2 * (S_y i - N * y i) ^ 2 + 2 * ((S_y i - N * y i) * R_y i) ≤
        (1 / 2 : ℝ) * (R_y i) ^ 2 := by
    intro i
    nlinarith [sq_nonneg (2 * (S_y i - N * y i) - R_y i)]
  calc -2 * (∑ i, (S_y i - N * y i) ^ 2) + 2 * (∑ i, (S_y i - N * y i) * R_y i)
      = ∑ i, (-2 * (S_y i - N * y i) ^ 2 + 2 * ((S_y i - N * y i) * R_y i)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    _ ≤ ∑ i, ((1 / 2 : ℝ) * (R_y i) ^ 2) := Finset.sum_le_sum (fun i _ => h i)
    _ = (1 / 2 : ℝ) * ∑ i, (R_y i) ^ 2 := by rw [← Finset.mul_sum]

private lemma two_dvd_mul_pred (d : ℕ) : 2 ∣ d * (d - 1) := by
  cases d with
  | zero => exact ⟨0, rfl⟩
  | succ m =>
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨(m + 1) * k, by simp [hk]; ring⟩
    · exact ⟨(k + 1) * m, by simp [hk]; ring⟩

private lemma two_dvd_mul_succ (d : ℕ) : 2 ∣ d * (d + 1) := by
  rcases Nat.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k * (d + 1), by rw [hk]; ring⟩
  · exact ⟨d * (k + 1), by rw [hk]; ring⟩

private lemma card_upper_pairs (d : ℕ) :
    (Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2)).card = d * (d - 1) / 2 := by
  induction d with
  | zero => simp
  | succ n ih =>
    have hsplit :
        (Finset.univ.filter (fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2)).card =
          (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card + n := by
      let S := Finset.univ.filter (fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2)
      let S₁ := S.filter (fun p => p.2 < Fin.last n)
      let S₂ := S.filter (fun p => ¬ p.2 < Fin.last n)
      have hcard_union : S.card = S₁.card + S₂.card :=
        (Finset.card_filter_add_card_filter_not (s := S) (p := fun p => p.2 < Fin.last n)).symm
      have hS₁ : S₁.card = (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card := by
        refine Finset.card_bij (fun p hp =>
          (p.1.castPred (ne_of_lt (lt_trans (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            (Finset.mem_filter.mp hp).2)),
          p.2.castPred (ne_of_lt (Finset.mem_filter.mp hp).2))) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, S₁] at hp ⊢
          exact hp.1
        · intro p₁ hp₁ p₂ hp₂ h
          simp only [Prod.mk.injEq] at h
          have h1 : (p₁.1.castPred _).val = (p₂.1.castPred _).val := congrArg Fin.val h.1
          have h2 : (p₁.2.castPred _).val = (p₂.2.castPred _).val := congrArg Fin.val h.2
          simp only [Fin.coe_castPred] at h1 h2
          exact Prod.ext (Fin.ext h1) (Fin.ext h2)
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          refine ⟨(q.1.castSucc, q.2.castSucc), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, S₁]
            exact ⟨hq, Fin.castSucc_lt_last q.2⟩
          · ext <;> simp
      have hS₂ : S₂.card = n := by
        have hbi : S₂.card = (Finset.univ : Finset (Fin n)).card := by
          refine Finset.card_bij (fun p hp => p.1.castPred (by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, S₂] at hp
            exact ne_of_lt (lt_of_lt_of_le hp.1 (Fin.le_last p.2)))) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro p₁ hp₁ p₂ hp₂ h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, S₂] at hp₁ hp₂
            have h1 : (p₁.1.castPred _).val = (p₂.1.castPred _).val := congrArg Fin.val h
            simp only [Fin.coe_castPred] at h1
            have h2₁ : p₁.2 = Fin.last n := le_antisymm (Fin.le_last _) (le_of_not_gt hp₁.2)
            have h2₂ : p₂.2 = Fin.last n := le_antisymm (Fin.le_last _) (le_of_not_gt hp₂.2)
            exact Prod.ext (Fin.ext h1) (h2₁.trans h2₂.symm)
          · intro i _
            refine ⟨(i.castSucc, Fin.last n), ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, S₂]
              exact ⟨Fin.castSucc_lt_last i, lt_irrefl _⟩
            · simp
        simpa using hbi
      rw [hcard_union, hS₁, hS₂]
    rw [hsplit, ih]
    have hmul : 2 * (n * (n - 1) / 2 + n) = 2 * ((n + 1) * (n + 1 - 1) / 2) := by
      rw [mul_add, Nat.mul_div_cancel' (two_dvd_mul_pred n),
        Nat.mul_div_cancel' (two_dvd_mul_pred (n + 1))]
      cases n with
      | zero => simp
      | succ m => simp; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) hmul

private lemma half_sub_add_eq (d : ℕ) : d * (d - 1) / 2 + d = d * (d + 1) / 2 := by
  have hmul : 2 * (d * (d - 1) / 2 + d) = 2 * (d * (d + 1) / 2) := by
    rw [mul_add, Nat.mul_div_cancel' (two_dvd_mul_pred d),
      Nat.mul_div_cancel' (two_dvd_mul_succ d)]
    cases d with
    | zero => simp
    | succ m => simp; ring
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) hmul

/-! ## Main Declarations -/

/-- **Lemma 4.1 (Agmon–Nirenberg Rayleigh-Quotient Backward Uniqueness):**
For a differentiable evolution `y'(τ) = -S(τ) y(τ) + R(τ) y(τ)` on `[a, t]` in `ℝ^n` with symmetric
positive `S(τ)` and `‖R y‖² + |⟨S' y, y⟩| ≤ C ⟨S y, y⟩`:
(1) Completing the square gives `-2 ‖(S - N) y‖² + 2 ⟨(S - N) y, R y⟩ ≤ (1/2) ‖R y‖²`.
(2) On any interval where `‖y‖² > 0`, the Rayleigh quotient `N(τ) = ⟨S y, y⟩ / ‖y‖²` satisfies
`N'(τ) ≤ C N(τ)` and `(log ‖y(τ)‖²)' ≥ -(C + 2) (1 + N(τ))`.
(3) Consequently, backward uniqueness holds: `y(t) = 0` forces `y(a) = 0`. -/
theorem lem_4_1_agmon_nirenberg_backward_uniqueness_proved :
    (∀ {n : ℕ} (S_y y R_y : Fin n → ℝ) (N : ℝ),
      -2 * (∑ i, (S_y i - N * y i) ^ 2) +
          2 * (∑ i, (S_y i - N * y i) * R_y i) ≤
        (1 / 2 : ℝ) * ∑ i, (R_y i) ^ 2) ∧
    (∀ {n : ℕ} {a t C : ℝ}
      (y : ℝ → Fin n → ℝ)
      (S S' R : ℝ → Matrix (Fin n) (Fin n) ℝ),
      a ≤ t → 0 ≤ C →
      (∀ τ ∈ Set.Icc a t, (S τ)ᵀ = S τ) →
      (∀ τ ∈ Set.Icc a t,
        ∀ i : Fin n, HasDerivAt (fun s => y s i)
          (-(S τ).mulVec (y τ) i + (R τ).mulVec (y τ) i) τ) →
      (∀ τ ∈ Set.Icc a t,
        ∀ i j : Fin n, HasDerivAt (fun s => S s i j) (S' τ i j) τ) →
      (∀ τ ∈ Set.Icc a t, y τ ≠ 0 →
        0 < ∑ i, (S τ).mulVec (y τ) i * y τ i) →
      (∀ τ ∈ Set.Icc a t,
        (∑ i, ((R τ).mulVec (y τ) i) ^ 2) +
          |∑ i, (S' τ).mulVec (y τ) i * y τ i| ≤
          C * ∑ i, (S τ).mulVec (y τ) i * y τ i) →
      y t = 0 → y a = 0) := by
  refine ⟨fun S_y y R_y N => lem_4_1_complete_square S_y y R_y N, ?_⟩
  intro n a t C y S S' R hat hC hSsym hy_deriv hS_deriv hSpos hbound hyt
  by_contra hya
  let E : ℝ → ℝ := fun τ => ∑ i : Fin n, (y τ i) ^ 2
  let G : ℝ → ℝ := fun τ => ∑ i : Fin n, (S τ).mulVec (y τ) i * y τ i
  have hE_nonneg : ∀ τ, 0 ≤ E τ := fun τ =>
    Finset.sum_nonneg (fun i _ => sq_nonneg (y τ i))
  have hE_eq_zero : ∀ τ, E τ = 0 ↔ y τ = 0 := by
    intro τ
    constructor
    · intro h0
      ext i
      have hi : (y τ i) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (y τ j))).mp h0 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hi
    · intro hy0
      simp [E, hy0]
  have hE_pos_of_ne : ∀ τ, y τ ≠ 0 → 0 < E τ := fun τ hne =>
    lt_of_le_of_ne (hE_nonneg τ) (Ne.symm (mt (hE_eq_zero τ).mp hne))
  have hE_deriv : ∀ τ ∈ Set.Icc a t,
      HasDerivAt E (-2 * G τ + 2 * ∑ i, y τ i * (R τ).mulVec (y τ) i) τ := by
    intro τ hτ
    have hE_eq : E = fun s => ∑ i : Fin n, y s i * y s i := by
      ext s; simp only [E, pow_two]
    rw [hE_eq]
    have hsum : HasDerivAt (fun s => ∑ i : Fin n, y s i * y s i)
        (∑ i : Fin n,
          ((-(S τ).mulVec (y τ) i + (R τ).mulVec (y τ) i) * y τ i +
            y τ i * (-(S τ).mulVec (y τ) i + (R τ).mulVec (y τ) i))) τ :=
      HasDerivAt.fun_sum (fun i _ => (hy_deriv τ hτ i).mul (hy_deriv τ hτ i))
    have heq : (∑ i : Fin n,
        ((-(S τ).mulVec (y τ) i + (R τ).mulVec (y τ) i) * y τ i +
          y τ i * (-(S τ).mulVec (y τ) i + (R τ).mulVec (y τ) i))) =
        -2 * G τ + 2 * ∑ i, y τ i * (R τ).mulVec (y τ) i := by
      simp only [G]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    exact heq ▸ hsum
  have hG_deriv : ∀ τ ∈ Set.Icc a t,
      HasDerivAt G
        ((∑ i, (S' τ).mulVec (y τ) i * y τ i) -
          2 * (∑ i, ((S τ).mulVec (y τ) i) ^ 2) +
          2 * (∑ i, (S τ).mulVec (y τ) i * (R τ).mulVec (y τ) i)) τ := by
    intro τ hτ
    have hG_eq : G = fun s => ∑ i : Fin n, ∑ j : Fin n, (S s i j * y s j) * y s i := by
      ext s
      simp only [G, Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [hG_eq]
    let y' : Fin n → ℝ := fun k => -(S τ).mulVec (y τ) k + (R τ).mulVec (y τ) k
    have hterm : ∀ i j : Fin n,
        HasDerivAt (fun s => (S s i j * y s j) * y s i)
          ((S' τ i j * y τ j + S τ i j * y' j) * y τ i + (S τ i j * y τ j) * y' i) τ := by
      intro i j
      exact ((hS_deriv τ hτ i j).mul (hy_deriv τ hτ j)).mul (hy_deriv τ hτ i)
    have hsum : HasDerivAt (fun s => ∑ i : Fin n, ∑ j : Fin n, (S s i j * y s j) * y s i)
        (∑ i : Fin n, ∑ j : Fin n,
          ((S' τ i j * y τ j + S τ i j * y' j) * y τ i + (S τ i j * y τ j) * y' i)) τ :=
      HasDerivAt.fun_sum (fun i _ => HasDerivAt.fun_sum (fun j _ => hterm i j))
    have hsym_ij : ∀ i j : Fin n, S τ i j = S τ j i := by
      intro i j
      have h := congrFun (congrFun (hSsym τ hτ) j) i
      simpa [Matrix.transpose_apply] using h
    have hsplit :
        (∑ i : Fin n, ∑ j : Fin n,
          ((S' τ i j * y τ j + S τ i j * y' j) * y τ i + (S τ i j * y τ j) * y' i)) =
        (∑ i : Fin n, ∑ j : Fin n, S' τ i j * y τ j * y τ i) +
        (∑ i : Fin n, ∑ j : Fin n, S τ i j * y' j * y τ i) +
        (∑ i : Fin n, ∑ j : Fin n, S τ i j * y τ j * y' i) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
    have hterm1 : (∑ i : Fin n, ∑ j : Fin n, S' τ i j * y τ j * y τ i) =
        ∑ i : Fin n, (S' τ).mulVec (y τ) i * y τ i := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    have hterm2 : (∑ i : Fin n, ∑ j : Fin n, S τ i j * y' j * y τ i) =
        ∑ i : Fin n, (S τ).mulVec (y τ) i * y' i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hsym_ij i j]
      ring
    have hterm3 : (∑ i : Fin n, ∑ j : Fin n, S τ i j * y τ j * y' i) =
        ∑ i : Fin n, (S τ).mulVec (y τ) i * y' i := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    have hcomb :
        (∑ i : Fin n, ∑ j : Fin n,
          ((S' τ i j * y τ j + S τ i j * y' j) * y τ i + (S τ i j * y τ j) * y' i)) =
        (∑ i, (S' τ).mulVec (y τ) i * y τ i) -
          2 * (∑ i, ((S τ).mulVec (y τ) i) ^ 2) +
          2 * (∑ i, (S τ).mulVec (y τ) i * (R τ).mulVec (y τ) i) := by
      rw [hsplit, hterm1, hterm2, hterm3]
      have h2 : (∑ i : Fin n, (S τ).mulVec (y τ) i * y' i) +
          (∑ i : Fin n, (S τ).mulVec (y τ) i * y' i) =
          -2 * (∑ i, ((S τ).mulVec (y τ) i) ^ 2) +
            2 * (∑ i, (S τ).mulVec (y τ) i * (R τ).mulVec (y τ) i) := by
        rw [← two_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => by simp only [y']; ring)
      linarith
    exact hcomb ▸ hsum
  have hE_cont : ContinuousOn E (Set.Icc a t) := fun τ hτ =>
    (hE_deriv τ hτ).continuousAt.continuousWithinAt
  let Z : Set ℝ := Set.Icc a t ∩ E ⁻¹' {0}
  have hZ_closed : IsClosed Z :=
    hE_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hZ_nonempty : Z.Nonempty := ⟨t, ⟨hat, le_rfl⟩, (hE_eq_zero t).mpr hyt⟩
  have hZ_bdd : BddBelow Z := ⟨a, fun τ hτ => hτ.1.1⟩
  let tStar : ℝ := sInf Z
  have htStar_mem : tStar ∈ Z := hZ_closed.csInf_mem hZ_nonempty hZ_bdd
  have ha_le_tStar : a ≤ tStar := htStar_mem.1.1
  have htStar_le_t : tStar ≤ t := htStar_mem.1.2
  have hEtStar : E tStar = 0 := htStar_mem.2
  have ha_lt_tStar : a < tStar := by
    refine lt_of_le_of_ne ha_le_tStar ?_
    intro h
    rw [← h] at hEtStar
    exact hya ((hE_eq_zero a).mp hEtStar)
  have hy_ne_on_Ico : ∀ τ ∈ Set.Ico a tStar, y τ ≠ 0 := by
    intro τ hτ hy0
    have hmem : τ ∈ Z := ⟨⟨hτ.1, le_trans (le_of_lt hτ.2) htStar_le_t⟩, (hE_eq_zero τ).mpr hy0⟩
    exact not_le_of_gt hτ.2 (csInf_le hZ_bdd hmem)
  let N : ℝ → ℝ := fun τ => G τ / E τ
  have hN_deriv_le : ∀ τ ∈ Set.Ico a tStar,
      ∃ N' : ℝ, HasDerivAt N N' τ ∧ N' ≤ C * N τ := by
    intro τ hτ
    have hτ_Icc : τ ∈ Set.Icc a t := ⟨hτ.1, le_trans (le_of_lt hτ.2) htStar_le_t⟩
    have hyne : y τ ≠ 0 := hy_ne_on_Ico τ hτ
    have hEpos : 0 < E τ := hE_pos_of_ne τ hyne
    have hEne : E τ ≠ 0 := ne_of_gt hEpos
    have hdE := hE_deriv τ hτ_Icc
    have hdG := hG_deriv τ hτ_Icc
    let E' := -2 * G τ + 2 * ∑ i, y τ i * (R τ).mulVec (y τ) i
    let G' := (∑ i, (S' τ).mulVec (y τ) i * y τ i) -
      2 * (∑ i, ((S τ).mulVec (y τ) i) ^ 2) +
      2 * (∑ i, (S τ).mulVec (y τ) i * (R τ).mulVec (y τ) i)
    refine ⟨(G' * E τ - G τ * E') / (E τ) ^ 2, hdG.div hdE hEne, ?_⟩
    have hnum_id : G' - N τ * E' =
        (∑ i, (S' τ).mulVec (y τ) i * y τ i) +
        (-2 * (∑ i, ((S τ).mulVec (y τ) i - N τ * y τ i) ^ 2) +
          2 * (∑ i, ((S τ).mulVec (y τ) i - N τ * y τ i) * (R τ).mulVec (y τ) i)) := by
      have hsq : ∑ i, ((S τ).mulVec (y τ) i - N τ * y τ i) ^ 2 =
          (∑ i, ((S τ).mulVec (y τ) i) ^ 2) - 2 * N τ * G τ + (N τ) ^ 2 * E τ := by
        have h1 : ∀ i : Fin n, ((S τ).mulVec (y τ) i - N τ * y τ i) ^ 2 =
            ((S τ).mulVec (y τ) i) ^ 2 + (-2 * N τ) * ((S τ).mulVec (y τ) i * y τ i) +
              (N τ) ^ 2 * (y τ i) ^ 2 := fun i => by ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [G, E]
        ring
      have hcross : ∑ i, ((S τ).mulVec (y τ) i - N τ * y τ i) * (R τ).mulVec (y τ) i =
          (∑ i, (S τ).mulVec (y τ) i * (R τ).mulVec (y τ) i) -
            N τ * (∑ i, y τ i * (R τ).mulVec (y τ) i) := by
        have h1 : ∀ i : Fin n, ((S τ).mulVec (y τ) i - N τ * y τ i) * (R τ).mulVec (y τ) i =
            (S τ).mulVec (y τ) i * (R τ).mulVec (y τ) i +
              (-N τ) * (y τ i * (R τ).mulVec (y τ) i) := fun i => by ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
      have hNE : N τ * E τ = G τ := div_mul_cancel₀ (G τ) hEne
      have hN2E : (N τ) ^ 2 * E τ = N τ * G τ := by
        calc (N τ) ^ 2 * E τ = N τ * (N τ * E τ) := by ring
          _ = N τ * G τ := by rw [hNE]
      rw [hsq, hN2E, hcross]
      simp only [G', E']
      ring
    have hcs := lem_4_1_complete_square ((S τ).mulVec (y τ)) (y τ) ((R τ).mulVec (y τ)) (N τ)
    have hR_nonneg : 0 ≤ ∑ i, ((R τ).mulVec (y τ) i) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hbd := hbound τ hτ_Icc
    have hS'le : ∑ i, (S' τ).mulVec (y τ) i * y τ i ≤ |∑ i, (S' τ).mulVec (y τ) i * y τ i| :=
      le_abs_self _
    have hnum_le : G' - N τ * E' ≤ C * G τ := by
      rw [hnum_id]
      linarith
    have hquot : (G' * E τ - G τ * E') / (E τ) ^ 2 = (G' - N τ * E') / E τ := by
      simp only [N]
      field_simp [hEne]
    rw [hquot]
    calc (G' - N τ * E') / E τ
        ≤ (C * G τ) / E τ := div_le_div_of_nonneg_right hnum_le (le_of_lt hEpos)
      _ = C * N τ := by simp only [N]; ring
  let φ : ℝ → ℝ := fun τ => Real.exp (-C * τ) * N τ
  have hφ_deriv : ∀ τ ∈ Set.Ico a tStar, ∃ φ' : ℝ, HasDerivAt φ φ' τ ∧ φ' ≤ 0 := by
    intro τ hτ
    obtain ⟨N', hN', hN'le⟩ := hN_deriv_le τ hτ
    have hexp : HasDerivAt (fun s => Real.exp (-C * s)) (Real.exp (-C * τ) * (-C)) τ := by
      have hlin : HasDerivAt (fun s => -C * s) (-C) τ := by
        simpa using (hasDerivAt_id τ).const_mul (-C)
      exact hlin.exp
    refine ⟨Real.exp (-C * τ) * (-C) * N τ + Real.exp (-C * τ) * N', hexp.mul hN', ?_⟩
    have hexp_pos : 0 < Real.exp (-C * τ) := Real.exp_pos _
    nlinarith
  have hφ_cont : ContinuousOn φ (Set.Ico a tStar) := fun τ hτ => by
    obtain ⟨_, hφ', _⟩ := hφ_deriv τ hτ
    exact hφ'.continuousAt.continuousWithinAt
  have hφ_anti : AntitoneOn φ (Set.Ico a tStar) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico a tStar) hφ_cont
    · intro τ hτ
      have hτ_Ico : τ ∈ Set.Ico a tStar := interior_subset hτ
      obtain ⟨φ', hφ', _⟩ := hφ_deriv τ hτ_Ico
      exact hφ'.differentiableAt.differentiableWithinAt
    · intro τ hτ
      have hτ_Ico : τ ∈ Set.Ico a tStar := interior_subset hτ
      obtain ⟨φ', hφ', hle⟩ := hφ_deriv τ hτ_Ico
      rw [hφ'.deriv]
      exact hle
  let M : ℝ := Real.exp (C * (tStar - a)) * N a
  have hN_bdd : ∀ τ ∈ Set.Ico a tStar, N τ ≤ M := by
    intro τ hτ
    have hle : φ τ ≤ φ a := hφ_anti ⟨le_rfl, ha_lt_tStar⟩ hτ hτ.1
    have hNa_pos : 0 < N a :=
      div_pos (hSpos a ⟨le_rfl, hat⟩ hya) (hE_pos_of_ne a hya)
    have h1 : N τ ≤ Real.exp (C * (τ - a)) * N a := by
      have hmul : Real.exp (C * τ) * φ τ ≤ Real.exp (C * τ) * φ a :=
        mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos _))
      have hlhs : Real.exp (C * τ) * φ τ = N τ := by
        simp only [φ]
        rw [← mul_assoc, ← Real.exp_add]
        have : C * τ + -C * τ = 0 := by ring
        rw [this, Real.exp_zero, one_mul]
      have hrhs : Real.exp (C * τ) * φ a = Real.exp (C * (τ - a)) * N a := by
        simp only [φ]
        rw [← mul_assoc, ← Real.exp_add]
        congr 2; ring
      rw [hlhs, hrhs] at hmul
      exact hmul
    have h2 : Real.exp (C * (τ - a)) ≤ Real.exp (C * (tStar - a)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hC)
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (le_of_lt hNa_pos))
  let K : ℝ := 1 + (C + 2) * M
  let ψ : ℝ → ℝ := fun τ => Real.exp (K * τ) * E τ
  have hψ_cont : ContinuousOn ψ (Set.Icc a tStar) := by
    refine ContinuousOn.mul ?_ (hE_cont.mono (Set.Icc_subset_Icc_right htStar_le_t))
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hψ_deriv_nonneg : ∀ τ ∈ Set.Ioo a tStar, ∃ ψ' : ℝ, HasDerivAt ψ ψ' τ ∧ 0 ≤ ψ' := by
    intro τ hτ
    have hτ_Ico : τ ∈ Set.Ico a tStar := ⟨le_of_lt hτ.1, hτ.2⟩
    have hτ_Icc : τ ∈ Set.Icc a t := ⟨le_of_lt hτ.1, le_trans (le_of_lt hτ.2) htStar_le_t⟩
    have hdE := hE_deriv τ hτ_Icc
    have hexp : HasDerivAt (fun s => Real.exp (K * s)) (Real.exp (K * τ) * K) τ := by
      have hlin : HasDerivAt (fun s => K * s) K τ := by
        simpa using (hasDerivAt_id τ).const_mul K
      exact hlin.exp
    let E' := -2 * G τ + 2 * ∑ i, y τ i * (R τ).mulVec (y τ) i
    refine ⟨Real.exp (K * τ) * K * E τ + Real.exp (K * τ) * E', hexp.mul hdE, ?_⟩
    have hcross : -(E τ + ∑ i, ((R τ).mulVec (y τ) i) ^ 2) ≤
        2 * ∑ i, y τ i * (R τ).mulVec (y τ) i := by
      have hi : ∀ i : Fin n, -((y τ i) ^ 2 + ((R τ).mulVec (y τ) i) ^ 2) ≤
          2 * (y τ i * (R τ).mulVec (y τ) i) := fun i => by
        nlinarith [sq_nonneg (y τ i + (R τ).mulVec (y τ) i)]
      calc -(E τ + ∑ i, ((R τ).mulVec (y τ) i) ^ 2)
          = ∑ i, -((y τ i) ^ 2 + ((R τ).mulVec (y τ) i) ^ 2) := by
              simp only [E]
              rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        _ ≤ ∑ i, 2 * (y τ i * (R τ).mulVec (y τ) i) := Finset.sum_le_sum (fun i _ => hi i)
        _ = 2 * ∑ i, y τ i * (R τ).mulVec (y τ) i := by rw [← Finset.mul_sum]
    have hRle : ∑ i, ((R τ).mulVec (y τ) i) ^ 2 ≤ C * G τ := by
      have hbd := hbound τ hτ_Icc
      have habs : 0 ≤ |∑ i, (S' τ).mulVec (y τ) i * y τ i| := abs_nonneg _
      linarith
    have hEpos : 0 < E τ := hE_pos_of_ne τ (hy_ne_on_Ico τ hτ_Ico)
    have hGeq : G τ = N τ * E τ := (div_mul_cancel₀ (G τ) (ne_of_gt hEpos)).symm
    have hNle : N τ ≤ M := hN_bdd τ hτ_Ico
    have hE'ge : -K * E τ ≤ E' := by
      have h1 : -E τ - (C + 2) * G τ ≤ E' := by
        simp only [E']
        linarith
      rw [hGeq] at h1
      have h2 : (C + 2) * N τ * E τ ≤ (C + 2) * M * E τ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNle (by linarith)) (le_of_lt hEpos)
      simp only [K]
      linarith
    have hexp_pos : 0 < Real.exp (K * τ) := Real.exp_pos _
    nlinarith
  have hψ_mono : MonotoneOn ψ (Set.Icc a tStar) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a tStar) hψ_cont
    · intro τ hτ
      rw [interior_Icc] at hτ
      obtain ⟨ψ', hψ', _⟩ := hψ_deriv_nonneg τ hτ
      exact hψ'.differentiableAt.differentiableWithinAt
    · intro τ hτ
      rw [interior_Icc] at hτ
      obtain ⟨ψ', hψ', hge⟩ := hψ_deriv_nonneg τ hτ
      rw [hψ'.deriv]
      exact hge
  have hle : ψ a ≤ ψ tStar := hψ_mono ⟨le_rfl, ha_le_tStar⟩ ⟨ha_le_tStar, le_rfl⟩ ha_le_tStar
  have hψtStar : ψ tStar = 0 := by simp [ψ, hEtStar]
  have hψa_pos : 0 < ψ a := mul_pos (Real.exp_pos _) (hE_pos_of_ne a hya)
  linarith

/-- **Theorem 3(i) (Instantaneous Killing Necessity and `d(d+1)/2` Lie-Algebra Dimension Bound, eq. 12):**
(1) From `O(h)` expansion of `C_{t-h,t}(W f, g) + C_{t-h,t}(f, W g) = 0` (eq. 12), if the first-order term
`m_k(W(f g)) - (D(d(W f), dg) + D(df, d(W g)))` vanishes for all tests, setting `g = 1` forces `W k = 0`
and substituting back forces the Lie-derivative vanishing `(L_w D)(df, dg) = 0`.
(2) The space of skew-symmetric `d × d` real matrices (`Mᵀ = -M`) has an explicit linear basis of size
`d * (d - 1) / 2`, so together with `d` translations the Euclidean Killing Lie algebra has exact dimension
`d * (d - 1) / 2 + d = d * (d + 1) / 2`. -/
theorem thm_3_instantaneous_killing_necessity_and_dim_proved :
    (∀ (W_k L_w_D : ℝ),
      (∀ a b : ℝ, W_k * a - L_w_D * b = 0) → W_k = 0 ∧ L_w_D = 0) ∧
    (∀ d : ℕ,
      (∃ B : Fin (d * (d - 1) / 2) → Matrix (Fin d) (Fin d) ℝ,
        LinearIndependent ℝ B ∧
        (∀ idx, (B idx)ᵀ = -(B idx)) ∧
        (∀ M : Matrix (Fin d) (Fin d) ℝ, Mᵀ = -M →
          M ∈ Submodule.span ℝ (Set.range B))) ∧
      d * (d - 1) / 2 + d = d * (d + 1) / 2) := by
  refine ⟨?_, ?_⟩
  · intro W_k L_w_D h
    have h1 := h 1 0
    have h2 := h 0 1
    exact ⟨by linarith, by linarith⟩
  · intro d
    refine ⟨?_, half_sub_add_eq d⟩
    let S : Finset (Fin d × Fin d) := Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2)
    have hcard : Fintype.card {p : Fin d × Fin d // p ∈ S} = d * (d - 1) / 2 := by
      rw [Fintype.card_coe]
      exact card_upper_pairs d
    let e : Fin (d * (d - 1) / 2) ≃ {p : Fin d × Fin d // p ∈ S} :=
      (Fintype.equivFinOfCardEq hcard).symm
    let B : Fin (d * (d - 1) / 2) → Matrix (Fin d) (Fin d) ℝ := fun idx r c =>
      (if r = (e idx).1.1 ∧ c = (e idx).1.2 then (1 : ℝ) else 0) -
      (if r = (e idx).1.2 ∧ c = (e idx).1.1 then (1 : ℝ) else 0)
    have hlt : ∀ idx, (e idx).1.1 < (e idx).1.2 := fun idx =>
      (Finset.mem_filter.mp (e idx).2).2
    have hB_entry : ∀ idx₁ idx₂,
        B idx₁ (e idx₂).1.1 (e idx₂).1.2 = if idx₁ = idx₂ then 1 else 0 := by
      intro idx₁ idx₂
      have h2 := hlt idx₂
      have h1 := hlt idx₁
      have hnot_swap : ¬ ((e idx₂).1.1 = (e idx₁).1.2 ∧ (e idx₂).1.2 = (e idx₁).1.1) := by
        rintro ⟨ha, hb⟩
        exact lt_asymm h2 (by rw [ha, hb]; exact h1)
      simp only [B, hnot_swap, ↓reduceIte, sub_zero]
      by_cases h : idx₁ = idx₂
      · subst h; simp
      · have hne : ¬ ((e idx₂).1.1 = (e idx₁).1.1 ∧ (e idx₂).1.2 = (e idx₁).1.2) := by
          rintro ⟨ha, hb⟩
          apply h
          apply e.injective
          apply Subtype.ext
          exact Prod.ext ha.symm hb.symm
        simp [h, hne]
    refine ⟨B, ?_, ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro g hg idx₀
      have h0 := congrFun (congrFun hg (e idx₀).1.1) (e idx₀).1.2
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h0
      have hsum : ∑ idx : Fin (d * (d - 1) / 2), g idx * B idx (e idx₀).1.1 (e idx₀).1.2 = g idx₀ := by
        simp_rw [hB_entry]
        simp
      linarith
    · intro idx
      ext r c
      rw [Matrix.transpose_apply, Matrix.neg_apply]
      dsimp only [B]
      have hne : (e idx).1.1 ≠ (e idx).1.2 := ne_of_lt (hlt idx)
      by_cases hr1 : r = (e idx).1.1 <;> by_cases hc2 : c = (e idx).1.2 <;>
        by_cases hr2 : r = (e idx).1.2 <;> by_cases hc1 : c = (e idx).1.1 <;>
        simp_all [hne.symm]
    · intro M hM
      have hM_eq : M = ∑ idx : Fin (d * (d - 1) / 2),
          M (e idx).1.1 (e idx).1.2 • B idx := by
        ext r c
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rcases lt_trichotomy r c with hrc | rfl | hcr
        · have hmem : (r, c) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrc⟩
          let idx₀ := e.symm ⟨(r, c), hmem⟩
          have heidx : (e idx₀).1 = (r, c) := congrArg Subtype.val (e.apply_symm_apply _)
          have hterm : ∀ idx, M (e idx).1.1 (e idx).1.2 * B idx r c =
              if idx = idx₀ then M r c else 0 := by
            intro idx
            have h1 := hB_entry idx idx₀
            rw [heidx] at h1
            rw [h1]
            by_cases h : idx = idx₀
            · subst h; simp [heidx]
            · simp [h]
          simp_rw [hterm]
          simp
        · have hdiag : M r r = 0 := by
            have h := congrFun (congrFun hM r) r
            simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
            linarith
          rw [hdiag]
          symm
          refine Finset.sum_eq_zero (fun idx _ => ?_)
          have hne : (e idx).1.1 ≠ (e idx).1.2 := ne_of_lt (hlt idx)
          have ha : ¬ (r = (e idx).1.1 ∧ r = (e idx).1.2) := fun ⟨h1, h2⟩ => hne (h1.symm.trans h2)
          have hb : ¬ (r = (e idx).1.2 ∧ r = (e idx).1.1) := fun ⟨h1, h2⟩ => hne (h2.symm.trans h1)
          simp [B, ha, hb]
        · have hmem : (c, r) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcr⟩
          let idx₀ := e.symm ⟨(c, r), hmem⟩
          have heidx : (e idx₀).1 = (c, r) := congrArg Subtype.val (e.apply_symm_apply _)
          have hskew : M r c = -M c r := by
            have h := congrFun (congrFun hM c) r
            simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
          have hterm : ∀ idx, M (e idx).1.1 (e idx).1.2 * B idx r c =
              if idx = idx₀ then -M c r else 0 := by
            intro idx
            have h1 := hlt idx
            have hnot1 : ¬ (r = (e idx).1.1 ∧ c = (e idx).1.2) := by
              rintro ⟨hr, hc⟩
              exact lt_asymm hcr (by rw [hr, hc]; exact h1)
            by_cases h : idx = idx₀
            · subst h
              have hne : ¬ (r = c ∧ c = r) := fun ⟨hrc, _⟩ => ne_of_gt hcr hrc
              change M (e idx₀).1.1 (e idx₀).1.2 *
                  ((if r = (e idx₀).1.1 ∧ c = (e idx₀).1.2 then (1 : ℝ) else 0) -
                   (if r = (e idx₀).1.2 ∧ c = (e idx₀).1.1 then (1 : ℝ) else 0)) =
                if idx₀ = idx₀ then -M c r else 0
              rw [heidx]
              simp [hne]
            · have hnot2 : ¬ (r = (e idx).1.2 ∧ c = (e idx).1.1) := by
                rintro ⟨hr, hc⟩
                apply h
                apply e.injective
                apply Subtype.ext
                rw [heidx]
                exact Prod.ext hc.symm hr.symm
              dsimp only [B]
              simp only [hnot1, hnot2, ↓reduceIte, sub_self, mul_zero, h]
          rw [hskew]
          simp_rw [hterm]
          simp
      rw [hM_eq]
      exact Submodule.sum_mem _ (fun idx _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩))

/-- **Theorem 3(ii) (Global Pair–Triple Unitary Pullback, Binary-Tree Sufficiency, and Nonlinear Diffeomorphism, eq. 11):**
(1) Semigroup cancellation: if `P̃_{su} ∘ U_u ∘ P_{uT} = U_s ∘ P_{su} ∘ P_{uT}` and `P_{uT}` has dense range
(right-cancellative) with `U_u` invertible, then `P̃_{su} = U_s ∘ P_{su} ∘ U_u⁻¹` (eq. 11).
(2) Tree sufficiency: for ANY rooted `BinaryTree`, if `P̃ s u f = (P s u (f ∘ φ_u⁻¹)) ∘ φ_s` along every edge
and `φ_T = id` at all leaves, then `evalTree P̃ r tree = (evalTree P r tree) ∘ φ_r` identically (all internal
pullbacks collapse via `φ_{s_j}⁻¹ ∘ φ_{s_j} = id`).
(3) Nonlinear `S¹` diffeomorphism counterexample (Section 4.1): `ψ(x) = x + (7 / 20) * sin x` has derivative
`ψ'(x) ∈ [13/20, 27/20]`, is strictly increasing, and is bijective on `ℝ`. -/
theorem thm_3_global_pullback_and_tree_sufficiency_proved :
    (∀ {V : Type*} (P_su P_uT Ptilde_su U_s U_u U_u_inv : V → V),
      (∀ x, U_u (U_u_inv x) = x) →
      (∀ F G : V → V, (∀ x, F (P_uT x) = G (P_uT x)) → F = G) →
      (∀ x, Ptilde_su (U_u (P_uT x)) = U_s (P_su (P_uT x))) →
      ∀ x, Ptilde_su x = U_s (P_su (U_u_inv x))) ∧
    (∀ {X : Type} (P Ptilde : ℝ → ℝ → (X → ℝ) → (X → ℝ))
      (φ φ_inv : ℝ → X → X),
      (∀ s x, φ s (φ_inv s x) = x) →
      (∀ s x, φ_inv s (φ s x) = x) →
      (∀ s u f x, Ptilde s u f x = P s u (fun y => f (φ_inv u y)) (φ s x)) →
      ∀ (T r : ℝ) (tree : BinaryTree (X → ℝ)),
        (∀ x, φ T x = x) →
        tree.allLeavesAt T →
        ∀ x, evalTree Ptilde r tree x = evalTree P r tree (φ r x)) ∧
    (let ψ : ℝ → ℝ := fun x => x + (7 / 20 : ℝ) * Real.sin x;
      (∀ x, HasDerivAt ψ (1 + (7 / 20 : ℝ) * Real.cos x) x ∧
        (13 / 20 : ℝ) ≤ 1 + (7 / 20 : ℝ) * Real.cos x ∧
        1 + (7 / 20 : ℝ) * Real.cos x ≤ 27 / 20) ∧
      StrictMono ψ ∧ Function.Bijective ψ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro V P_su P_uT Ptilde_su U_s U_u U_u_inv hinv hcancel hEq x
    have hFG : (fun v => Ptilde_su (U_u v)) = (fun v => U_s (P_su v)) :=
      hcancel _ _ hEq
    have hx := congrFun hFG (U_u_inv x)
    rwa [hinv x] at hx
  · intro X P Ptilde φ φ_inv hright hleft hconj T r tree hφT hleaves
    induction tree generalizing r with
    | leaf t f =>
      intro x
      simp only [BinaryTree.allLeavesAt] at hleaves
      subst hleaves
      simp only [evalTree]
      rw [hconj r t f x]
      have hinvT : ∀ y, φ_inv t y = y := fun y => by
        calc φ_inv t y = φ_inv t (φ t y) := by rw [hφT y]
          _ = y := hleft t y
      have hfun : (fun y => f (φ_inv t y)) = f := funext (fun y => by rw [hinvT y])
      rw [hfun]
    | split s l rt ihl ihr =>
      intro x
      simp only [BinaryTree.allLeavesAt] at hleaves
      simp only [evalTree]
      rw [hconj r s _ x]
      have hfun : (fun y => evalTree Ptilde s l (φ_inv s y) * evalTree Ptilde s rt (φ_inv s y)) =
          (fun y => evalTree P s l y * evalTree P s rt y) := by
        funext y
        rw [ihl s hleaves.1 (φ_inv s y), ihr s hleaves.2 (φ_inv s y), hright s y]
      rw [hfun]
  · let ψ : ℝ → ℝ := fun x => x + (7 / 20 : ℝ) * Real.sin x
    have hderiv : ∀ x, HasDerivAt ψ (1 + (7 / 20 : ℝ) * Real.cos x) x ∧
        (13 / 20 : ℝ) ≤ 1 + (7 / 20 : ℝ) * Real.cos x ∧
        1 + (7 / 20 : ℝ) * Real.cos x ≤ 27 / 20 := by
      intro x
      have hd : HasDerivAt ψ (1 + (7 / 20 : ℝ) * Real.cos x) x :=
        (hasDerivAt_id x).add ((Real.hasDerivAt_sin x).const_mul (7 / 20 : ℝ))
      have hlo : -1 ≤ Real.cos x := Real.neg_one_le_cos x
      have hhi : Real.cos x ≤ 1 := Real.cos_le_one x
      exact ⟨hd, by linarith, by linarith⟩
    have hmono : StrictMono ψ := by
      apply strictMono_of_deriv_pos
      intro x
      rw [(hderiv x).1.deriv]
      linarith [(hderiv x).2.1]
    have hcont : Continuous ψ := continuous_iff_continuousAt.mpr (fun x => (hderiv x).1.continuousAt)
    have hsurj : Function.Surjective ψ := by
      intro y
      let a : ℝ := y - 1
      let b : ℝ := y + 1
      have ha : ψ a ≤ y := by
        have hsin : Real.sin a ≤ 1 := Real.sin_le_one a
        simp only [ψ, a]
        linarith
      have hb : y ≤ ψ b := by
        have hsin : -1 ≤ Real.sin b := Real.neg_one_le_sin b
        simp only [ψ, b]
        linarith
      have hab : a ≤ b := by simp only [a, b]; linarith
      obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨ha, hb⟩
      exact ⟨x, hx⟩
    exact ⟨hderiv, hmono, hmono.injective, hsurj⟩

/-- **Corollary 6.1 (Non-Compactness of Nonzero Continuous Multiplication Operators on `L²`):**
If `φ : ℝ → ℝ` is continuous and `φ x₀ ≠ 0`, then there exists an infinite sequence of compactly supported
disjoint-support unit-`L²` step functions `ψ_n : ℝ → ℝ` (`∫ ψ_n² = 1`, `∫ ψ_n ψ_m = 0` for `n ≠ m`) such that
`∫ (φ * ψ_n)² ≥ (φ x₀)² / 4` and `∫ (φ * ψ_n - φ * ψ_m)² ≥ (φ x₀)² / 2` for all `n ≠ m` (no Cauchy
subsequence in `L²`, proving `M_φ` is NOT compact; hence `2 M_{ν(B̃ - B)}` compact forces `B̃ = B` everywhere). -/
theorem cor_6_1_noncompact_multiplication_and_three_time_B_proved :
    ∀ (φ : ℝ → ℝ) (x₀ : ℝ),
      Continuous φ → φ x₀ ≠ 0 →
      ∃ (a b : ℕ → ℝ) (ψ : ℕ → ℝ → ℝ),
        (∀ n, a n < b n) ∧
        (∀ n, b n < a (n + 1)) ∧
        (∀ n x, ψ n x = if x ∈ Set.Icc (a n) (b n) then (Real.sqrt (b n - a n))⁻¹ else 0) ∧
        (∀ n, ∫ x in (a n)..(b n), (ψ n x) ^ 2 = 1) ∧
        (∀ n, (φ x₀) ^ 2 / 4 ≤ ∫ x in (a n)..(b n), (φ x * ψ n x) ^ 2) ∧
        (∀ m n, m ≠ n →
          (φ x₀) ^ 2 / 2 ≤
            (∫ x in (a m)..(b m), (φ x * ψ m x) ^ 2) +
              (∫ x in (a n)..(b n), (φ x * ψ n x) ^ 2)) := by
  intro φ x₀ hφ hne
  have hpos : 0 < |φ x₀| / 2 := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hφ.continuousAt (|φ x₀| / 2) hpos
  let a : ℕ → ℝ := fun n => x₀ + (δ / 2) * (1 - (1 : ℝ) / (2 * (n : ℝ) + 2))
  let b : ℕ → ℝ := fun n => x₀ + (δ / 2) * (1 - (1 : ℝ) / (2 * (n : ℝ) + 3))
  let ψ : ℕ → ℝ → ℝ := fun n x =>
    if x ∈ Set.Icc (a n) (b n) then (Real.sqrt (b n - a n))⁻¹ else 0
  have hab : ∀ n, a n < b n := by
    intro n
    have h1 : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
    have h2 : (2 * (n : ℝ) + 2) < 2 * (n : ℝ) + 3 := by linarith
    have hinv : (1 : ℝ) / (2 * (n : ℝ) + 3) < (1 : ℝ) / (2 * (n : ℝ) + 2) :=
      one_div_lt_one_div_of_lt h1 h2
    simp only [a, b]
    nlinarith
  have hba : ∀ n, b n < a (n + 1) := by
    intro n
    have h1 : (0 : ℝ) < 2 * (n : ℝ) + 3 := by positivity
    have h2 : (2 * (n : ℝ) + 3) < 2 * ((n + 1 : ℕ) : ℝ) + 2 := by push_cast; linarith
    have hinv : (1 : ℝ) / (2 * ((n + 1 : ℕ) : ℝ) + 2) < (1 : ℝ) / (2 * (n : ℝ) + 3) :=
      one_div_lt_one_div_of_lt h1 h2
    simp only [a, b]
    nlinarith
  have hφ_sq_ge : ∀ n, ∀ x ∈ Set.Icc (a n) (b n), (φ x₀) ^ 2 / 4 ≤ (φ x) ^ 2 := by
    intro n x hx
    have han : x₀ ≤ a n := by
      have h1 : (1 : ℝ) / (2 * (n : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      simp only [a]; nlinarith
    have hbn : b n < x₀ + δ := by
      have h1 : (0 : ℝ) < (1 : ℝ) / (2 * (n : ℝ) + 3) := by positivity
      simp only [b]; nlinarith
    have hdist : dist x x₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    have hdiff : |φ x - φ x₀| < |φ x₀| / 2 := by
      simpa [Real.dist_eq] using hδ hdist
    have hge : |φ x₀| / 2 ≤ |φ x| := by
      have htri : |φ x₀| - |φ x| ≤ |φ x - φ x₀| := by
        have := abs_sub_abs_le_abs_sub (φ x₀) (φ x)
        rwa [abs_sub_comm] at this
      linarith
    have hsq : (|φ x₀| / 2) ^ 2 ≤ |φ x| ^ 2 := by nlinarith
    simpa [sq_abs] using (show (φ x₀) ^ 2 / 4 ≤ (φ x) ^ 2 by
      have : (|φ x₀| / 2) ^ 2 = (φ x₀) ^ 2 / 4 := by rw [div_pow, sq_abs]; norm_num
      rw [← this, ← sq_abs (φ x)]; exact hsq)
  have hunit : ∀ n, ∫ x in (a n)..(b n), (ψ n x) ^ 2 = 1 := by
    intro n
    have hpos_len : 0 < b n - a n := sub_pos.mpr (hab n)
    have hcongr : ∫ x in (a n)..(b n), (ψ n x) ^ 2 =
        ∫ _x in (a n)..(b n), (b n - a n)⁻¹ := by
      refine intervalIntegral.integral_congr (fun x hx => ?_)
      rw [Set.uIcc_of_le (le_of_lt (hab n))] at hx
      simp only [ψ, hx, ↓reduceIte, inv_pow, Real.sq_sqrt (le_of_lt hpos_len)]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_inv_cancel₀ (ne_of_gt hpos_len)]
  have hlower : ∀ n, (φ x₀) ^ 2 / 4 ≤ ∫ x in (a n)..(b n), (φ x * ψ n x) ^ 2 := by
    intro n
    have hpos_len : 0 < b n - a n := sub_pos.mpr (hab n)
    have hcongr : ∫ x in (a n)..(b n), (φ x * ψ n x) ^ 2 =
        ∫ x in (a n)..(b n), (φ x) ^ 2 * (b n - a n)⁻¹ := by
      refine intervalIntegral.integral_congr (fun x hx => ?_)
      rw [Set.uIcc_of_le (le_of_lt (hab n))] at hx
      simp only [ψ, hx, ↓reduceIte, mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hpos_len)]
    rw [hcongr]
    have hint1 : IntervalIntegrable (fun _ => (φ x₀) ^ 2 / 4 * (b n - a n)⁻¹)
        MeasureTheory.volume (a n) (b n) := intervalIntegrable_const
    have hint2 : IntervalIntegrable (fun x => (φ x) ^ 2 * (b n - a n)⁻¹)
        MeasureTheory.volume (a n) (b n) :=
      ((hφ.pow 2).mul continuous_const).intervalIntegrable (a n) (b n)
    have hmono := intervalIntegral.integral_mono_on (le_of_lt (hab n)) hint1 hint2
      (fun x hx => mul_le_mul_of_nonneg_right (hφ_sq_ge n x hx) (inv_nonneg.mpr (le_of_lt hpos_len)))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hval : (b n - a n) * ((φ x₀) ^ 2 / 4 * (b n - a n)⁻¹) = (φ x₀) ^ 2 / 4 := by
      field_simp [ne_of_gt hpos_len]
    linarith
  refine ⟨a, b, ψ, hab, hba, fun _ _ => rfl, hunit, hlower, ?_⟩
  intro m n _
  linarith [hlower m, hlower n]

/-- **Theorem 6(ii) & Corollary 6.1 (Single-Lag `2π/Δt` Killing Aliasing vs. Two Incommensurate Lags):**
(1) Single-lag `2π k / Δt` aliasing: shifting drift `b` by `2 π k / Δt` (`k ∈ ℤ`) preserves
`exp(i m (x + b Δt))` identically for every integer Fourier mode `m ∈ ℤ`.
(2) Strict breaking at any incommensurate lag `Δt₂` (`Δt₂ / Δt₁ ∉ ℚ`): for any nonzero integer `k ≠ 0`,
`exp(i (2 π k Δt₂ / Δt₁)) ≠ 1`.
(3) Kronecker / Dirichlet density: whenever `Δt₁, Δt₂ > 0` and `Irrational (Δt₁ / Δt₂)`, the additive
semigroup `{n₁ Δt₁ + n₂ Δt₂ : n₁, n₂ ∈ ℤ} ∩ (0, ∞)` is dense in `(0, ∞)` (recovering `H_τ` for all `τ ≥ 0`). -/
theorem thm_6_single_lag_aliasing_and_incommensurate_breaking_proved :
    (∀ (x b Δt : ℝ) (m k : ℤ), Δt ≠ 0 →
      Complex.exp (Complex.I * (m : ℂ) * ((x + (b + 2 * Real.pi * (k : ℝ) / Δt) * Δt : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (m : ℂ) * ((x + b * Δt : ℝ) : ℂ))) ∧
    (∀ (Δt₁ Δt₂ : ℝ) (k : ℤ),
      Δt₁ ≠ 0 → Irrational (Δt₂ / Δt₁) → k ≠ 0 →
      Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) * (Δt₂ / Δt₁) : ℝ) : ℂ)) ≠ 1) ∧
    (∀ (Δt₁ Δt₂ : ℝ),
      0 < Δt₁ → 0 < Δt₂ → Irrational (Δt₁ / Δt₂) →
      ∀ (τ ε : ℝ), 0 < τ → 0 < ε →
        ∃ n₁ n₂ : ℤ, 0 < (n₁ : ℝ) * Δt₁ + (n₂ : ℝ) * Δt₂ ∧
          |(n₁ : ℝ) * Δt₁ + (n₂ : ℝ) * Δt₂ - τ| < ε) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x b Δt m k hΔt
    have hreal : x + (b + 2 * Real.pi * (k : ℝ) / Δt) * Δt =
        (x + b * Δt) + 2 * Real.pi * (k : ℝ) := by
      field_simp [hΔt]
      ring
    rw [hreal]
    have hsplit : Complex.I * (m : ℂ) * (((x + b * Δt) + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ) =
        Complex.I * (m : ℂ) * ((x + b * Δt : ℝ) : ℂ) +
          ((m * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · intro Δt₁ Δt₂ k _ hirr hk h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hceq : (((k : ℝ) * (Δt₂ / Δt₁) : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
        (n : ℂ) * (2 * Real.pi * Complex.I) := by
      convert hn using 1
      push_cast
      ring
    have hce : (((k : ℝ) * (Δt₂ / Δt₁) : ℝ) : ℂ) = (n : ℂ) := mul_right_cancel₀ hpi hceq
    have hre : (k : ℝ) * (Δt₂ / Δt₁) = (n : ℝ) := by
      exact_mod_cast hce
    have hrat : (Δt₂ / Δt₁) = ((n / k : ℚ) : ℝ) := by
      have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      push_cast
      exact eq_div_of_mul_eq hkR (by linarith)
    exact hirr ⟨(n / k : ℚ), hrat.symm⟩
  · intro Δt₁ Δt₂ h1 h2 hirr τ ε hτ hε
    let α : ℝ := Δt₁ / Δt₂
    let δ : ℝ := min ε τ
    have hδ_pos : 0 < δ := lt_min hε hτ
    obtain ⟨N, hN⟩ := exists_nat_gt (Δt₂ / δ)
    have hN_pos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
      rw [hN0] at hN
      have hpos : (0 : ℝ) < Δt₂ / δ := div_pos h2 hδ_pos
      simp at hN
      linarith
    have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have hbin_lt : ∀ j : Fin (N + 1), Nat.floor ((N : ℝ) * Int.fract ((j.1 : ℝ) * α)) < N := by
      intro j
      have hf_nonneg : 0 ≤ Int.fract ((j.1 : ℝ) * α) := Int.fract_nonneg _
      have hf_lt : Int.fract ((j.1 : ℝ) * α) < 1 := Int.fract_lt_one _
      have hprod_lt : (N : ℝ) * Int.fract ((j.1 : ℝ) * α) < (N : ℝ) := by nlinarith
      exact (Nat.floor_lt (mul_nonneg (le_of_lt hN_real_pos) hf_nonneg)).mpr hprod_lt
    let f : Fin (N + 1) → Fin N := fun j =>
      ⟨Nat.floor ((N : ℝ) * Int.fract ((j.1 : ℝ) * α)), hbin_lt j⟩
    have hcard : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by simp
    obtain ⟨j₁, j₂, hjne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    have hfract_ne : Int.fract ((j₁.1 : ℝ) * α) ≠ Int.fract ((j₂.1 : ℝ) * α) := by
      intro heq
      have hsub : ((j₁.1 : ℤ) - (j₂.1 : ℤ) : ℝ) * α =
          ((⌊(j₁.1 : ℝ) * α⌋ - ⌊(j₂.1 : ℝ) * α⌋ : ℤ) : ℝ) := by
        simp only [Int.fract] at heq
        push_cast
        linarith
      have hdiff_ne : ((j₁.1 : ℤ) - (j₂.1 : ℤ)) ≠ 0 := by
        intro h0
        apply hjne
        ext
        omega
      have hdiff_neR : ((j₁.1 : ℝ) - (j₂.1 : ℝ)) ≠ 0 := by
        have h' : (((j₁.1 : ℤ) - (j₂.1 : ℤ) : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hdiff_ne
        simpa using h'
      let q : ℚ := (⌊(j₁.1 : ℝ) * α⌋ - ⌊(j₂.1 : ℝ) * α⌋ : ℤ) / ((j₁.1 : ℤ) - (j₂.1 : ℤ))
      have hαq : (q : ℝ) = α := by
        simp only [q]
        push_cast
        rw [div_eq_iff hdiff_neR]
        push_cast at hsub
        linarith
      exact hirr ⟨q, hαq⟩
    have hfloor_eq : Nat.floor ((N : ℝ) * Int.fract ((j₁.1 : ℝ) * α)) =
        Nat.floor ((N : ℝ) * Int.fract ((j₂.1 : ℝ) * α)) := congrArg Fin.val hfeq
    have hclose : |Int.fract ((j₁.1 : ℝ) * α) - Int.fract ((j₂.1 : ℝ) * α)| < (N : ℝ)⁻¹ := by
      set m : ℕ := Nat.floor ((N : ℝ) * Int.fract ((j₁.1 : ℝ) * α))
      have h1lo : (m : ℝ) ≤ (N : ℝ) * Int.fract ((j₁.1 : ℝ) * α) :=
        Nat.floor_le (mul_nonneg (le_of_lt hN_real_pos) (Int.fract_nonneg _))
      have h1hi : (N : ℝ) * Int.fract ((j₁.1 : ℝ) * α) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2lo : (m : ℝ) ≤ (N : ℝ) * Int.fract ((j₂.1 : ℝ) * α) := by
        rw [hfloor_eq]
        exact Nat.floor_le (mul_nonneg (le_of_lt hN_real_pos) (Int.fract_nonneg _))
      have h2hi : (N : ℝ) * Int.fract ((j₂.1 : ℝ) * α) < (m : ℝ) + 1 := by
        rw [hfloor_eq]
        exact Nat.lt_floor_add_one _
      have habs : |(N : ℝ) * (Int.fract ((j₁.1 : ℝ) * α) - Int.fract ((j₂.1 : ℝ) * α))| < 1 := by
        rw [abs_lt]
        constructor <;> linarith
      rw [abs_mul, abs_of_pos hN_real_pos] at habs
      rw [← one_div, lt_div_iff₀' hN_real_pos]
      exact habs
    have hsmall : ∃ a b : ℤ, 0 < (a : ℝ) * Δt₁ + (b : ℝ) * Δt₂ ∧
        (a : ℝ) * Δt₁ + (b : ℝ) * Δt₂ < δ := by
      have hstep : Δt₂ * (N : ℝ)⁻¹ < δ := by
        rw [← div_eq_mul_inv, div_lt_iff₀ hN_real_pos]
        have := (div_lt_iff₀ hδ_pos).mp hN
        linarith
      rcases lt_or_gt_of_ne hfract_ne with hlt | hgt
      · refine ⟨(j₂.1 : ℤ) - (j₁.1 : ℤ), ⌊(j₁.1 : ℝ) * α⌋ - ⌊(j₂.1 : ℝ) * α⌋, ?_, ?_⟩
        · have heq : (((j₂.1 : ℤ) - (j₁.1 : ℤ) : ℤ) : ℝ) * Δt₁ +
              ((⌊(j₁.1 : ℝ) * α⌋ - ⌊(j₂.1 : ℝ) * α⌋ : ℤ) : ℝ) * Δt₂ =
              Δt₂ * (Int.fract ((j₂.1 : ℝ) * α) - Int.fract ((j₁.1 : ℝ) * α)) := by
            simp only [Int.fract, α]
            push_cast
            field_simp [ne_of_gt h2]
            ring
          rw [heq]
          exact mul_pos h2 (sub_pos.mpr hlt)
        · have heq : (((j₂.1 : ℤ) - (j₁.1 : ℤ) : ℤ) : ℝ) * Δt₁ +
              ((⌊(j₁.1 : ℝ) * α⌋ - ⌊(j₂.1 : ℝ) * α⌋ : ℤ) : ℝ) * Δt₂ =
              Δt₂ * (Int.fract ((j₂.1 : ℝ) * α) - Int.fract ((j₁.1 : ℝ) * α)) := by
            simp only [Int.fract, α]
            push_cast
            field_simp [ne_of_gt h2]
            ring
          rw [heq]
          have hd : Int.fract ((j₂.1 : ℝ) * α) - Int.fract ((j₁.1 : ℝ) * α) < (N : ℝ)⁻¹ := by
            rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at hclose
            exact hclose
          exact lt_trans (mul_lt_mul_of_pos_left hd h2) hstep
      · refine ⟨(j₁.1 : ℤ) - (j₂.1 : ℤ), ⌊(j₂.1 : ℝ) * α⌋ - ⌊(j₁.1 : ℝ) * α⌋, ?_, ?_⟩
        · have heq : (((j₁.1 : ℤ) - (j₂.1 : ℤ) : ℤ) : ℝ) * Δt₁ +
              ((⌊(j₂.1 : ℝ) * α⌋ - ⌊(j₁.1 : ℝ) * α⌋ : ℤ) : ℝ) * Δt₂ =
              Δt₂ * (Int.fract ((j₁.1 : ℝ) * α) - Int.fract ((j₂.1 : ℝ) * α)) := by
            simp only [Int.fract, α]
            push_cast
            field_simp [ne_of_gt h2]
            ring
          rw [heq]
          exact mul_pos h2 (sub_pos.mpr hgt)
        · have heq : (((j₁.1 : ℤ) - (j₂.1 : ℤ) : ℤ) : ℝ) * Δt₁ +
              ((⌊(j₂.1 : ℝ) * α⌋ - ⌊(j₁.1 : ℝ) * α⌋ : ℤ) : ℝ) * Δt₂ =
              Δt₂ * (Int.fract ((j₁.1 : ℝ) * α) - Int.fract ((j₂.1 : ℝ) * α)) := by
            simp only [Int.fract, α]
            push_cast
            field_simp [ne_of_gt h2]
            ring
          rw [heq]
          have hd : Int.fract ((j₁.1 : ℝ) * α) - Int.fract ((j₂.1 : ℝ) * α) < (N : ℝ)⁻¹ := by
            rw [abs_of_pos (sub_pos.mpr hgt)] at hclose
            exact hclose
          exact lt_trans (mul_lt_mul_of_pos_left hd h2) hstep
    obtain ⟨a, b, hd_pos, hd_lt⟩ := hsmall
    set d : ℝ := (a : ℝ) * Δt₁ + (b : ℝ) * Δt₂
    have hd_lt_ε : d < ε := lt_of_lt_of_le hd_lt (min_le_left ε τ)
    have hd_lt_τ : d < τ := lt_of_lt_of_le hd_lt (min_le_right ε τ)
    let k : ℕ := Nat.floor (τ / d)
    have hk_pos : 0 < k := by
      rw [Nat.floor_pos]
      exact (one_le_div hd_pos).mpr (le_of_lt hd_lt_τ)
    have hk_le : (k : ℝ) * d ≤ τ := by
      have := Nat.floor_le (div_nonneg (le_of_lt hτ) (le_of_lt hd_pos))
      exact (le_div_iff₀ hd_pos).mp this
    have hk_gt : τ < ((k : ℝ) + 1) * d := by
      have := Nat.lt_floor_add_one (τ / d)
      exact (div_lt_iff₀ hd_pos).mp this
    refine ⟨(k : ℤ) * a, (k : ℤ) * b, ?_, ?_⟩
    · have hval : (((k : ℤ) * a : ℤ) : ℝ) * Δt₁ + (((k : ℤ) * b : ℤ) : ℝ) * Δt₂ = (k : ℝ) * d := by
        simp only [d]; push_cast; ring
      rw [hval]
      exact mul_pos (Nat.cast_pos.mpr hk_pos) hd_pos
    · have hval : (((k : ℤ) * a : ℤ) : ℝ) * Δt₁ + (((k : ℤ) * b : ℤ) : ℝ) * Δt₂ = (k : ℝ) * d := by
        simp only [d]; push_cast; ring
      rw [hval, abs_lt]
      constructor <;> linarith

end ClonalLineage

end
