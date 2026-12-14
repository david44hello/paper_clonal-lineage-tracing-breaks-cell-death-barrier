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
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.TwoSidedIdeal.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Snapshot Undated Stationary Classification and Flat-Torus Shear-Bracket Control

Unconditional pure-Mathlib proofs of:
- `thm_4_integrated_lyapunov_identity_proved` (Theorem 4, eqs. 13–14)
- `thm_4_jacobi_commutator_chain_and_termination_proved` (Theorem 4(ii))
- `thm_4_semigroup_conjugation_sufficiency_proved` (Theorem 4(iii))
- `ex_5_1_torus_shear_commutators_proved` (Example 5.1, commutators)
- `ex_5_1_torus_fourth_order_coefficient_proved` (Example 5.1, exact `B D₀ γ / 48` coefficient)
-/

public section

noncomputable section

namespace ClonalLineage

open scoped BigOperators Matrix

/-! ## Theorem 4: Integrated Pair Lyapunov Identity, Jacobi Chain, and Semigroup Conjugation -/

/-- **Theorem 4 (Integrated Pair Lyapunov Identity & Recovery of `B`, eqs. 13–14):**
For a finite-dimensional autonomous generator `A = S + V` with `Sᵀ = S`, `Vᵀ = -V`, and differentiable
semigroup `E'(t) = (S + V) E(t)`, `E(0) = 1`, defining `Q(T) = 2 B ∫_0^T E(t)ᵀ E(t) dt`:
(1) `S * Q(T) + Q(T) * S + (Q(T) * V - V * Q(T)) = 2 B • (E(T)ᵀ * E(T) - 1)` (eq. 14).
(2) If `E(t) *ᵥ 1 = 1` for all `t ∈ [0, T]` and `E(t)ᵀ *ᵥ 1 = 1` (stationary measure preservation), then
`Q(T) *ᵥ 1 = (2 * B * T) • 1` (eq. 13), recovering `B = (Q(T) *ᵥ 1)_i / (2 * T)` for `T ≠ 0`. -/
theorem thm_4_integrated_lyapunov_identity_proved :
    ∀ {n : ℕ} (S V : Matrix (Fin n) (Fin n) ℝ)
      (E : ℝ → Matrix (Fin n) (Fin n) ℝ) (B T : ℝ),
      0 ≤ T → Sᵀ = S → Vᵀ = -V →
      E 0 = 1 →
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        ∀ i j : Fin n, HasDerivAt (fun s => E s i j) ((E t * (S + V)) i j) t) →
      (∀ i j : Fin n, ContinuousOn (fun t => ((E t)ᵀ * E t) i j) (Set.Icc 0 T)) →
      let Q : Matrix (Fin n) (Fin n) ℝ :=
        fun i j => 2 * B * ∫ t in (0 : ℝ)..T, ((E t)ᵀ * E t) i j
      S * Q + Q * S + (Q * V - V * Q) = (2 * B) • ((E T)ᵀ * E T - 1) ∧
      ((∀ t ∈ Set.Icc (0 : ℝ) T, (E t).mulVec (fun _ => 1) = (fun _ => 1) ∧
          (E t)ᵀ.mulVec (fun _ => 1) = (fun _ => 1)) →
        Q.mulVec (fun _ => 1) = (fun _ => 2 * B * T)) := by
  intro n S V E B T hT hS hV hE0 hEderiv hEcont
  dsimp only
  let M : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => (E t)ᵀ * E t
  let Q : Matrix (Fin n) (Fin n) ℝ :=
    fun i j => 2 * B * ∫ t in (0 : ℝ)..T, M t i j
  have hint_M : ∀ i j : Fin n,
      IntervalIntegrable (fun t => M t i j) MeasureTheory.volume 0 T :=
    fun i j => (hEcont i j).intervalIntegrable_of_Icc hT
  constructor
  · ext i j
    have hderiv_M : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun s => M s i j)
          (((S - V) * M t + M t * (S + V)) i j) t := by
      intro t ht
      rw [Set.uIcc_of_le hT] at ht
      have heq : (fun s => M s i j) = fun s => ∑ k : Fin n, E s k i * E s k j := by
        ext s
        simp [M, Matrix.mul_apply, Matrix.transpose_apply]
      rw [heq]
      have hd : HasDerivAt (fun s => ∑ k : Fin n, E s k i * E s k j)
          (∑ k : Fin n, ((E t * (S + V)) k i * E t k j + E t k i * (E t * (S + V)) k j)) t :=
        HasDerivAt.fun_sum (fun k _ => (hEderiv t ht k i).mul (hEderiv t ht k j))
      have hmat :
          (∑ k : Fin n, ((E t * (S + V)) k i * E t k j + E t k i * (E t * (S + V)) k j)) =
          ((S - V) * M t + M t * (S + V)) i j := by
        have h1 : (S + V)ᵀ = S - V := by
          rw [Matrix.transpose_add, hS, hV, sub_eq_add_neg]
        have hleft : (∑ k : Fin n, (E t * (S + V)) k i * E t k j) =
            ((S - V) * M t) i j := by
          have hl : ((E t * (S + V))ᵀ * E t) i j = ((S - V) * M t) i j := by
            simp only [M]
            rw [Matrix.transpose_mul, h1, Matrix.mul_assoc]
          rw [← hl]
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
        have hright : (∑ k : Fin n, E t k i * (E t * (S + V)) k j) =
            (M t * (S + V)) i j := by
          have hr : ((E t)ᵀ * (E t * (S + V))) i j = (M t * (S + V)) i j := by
            simp only [M]
            rw [Matrix.mul_assoc]
          rw [← hr]
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
        rw [Finset.sum_add_distrib, hleft, hright, Matrix.add_apply]
      exact hmat ▸ hd
    have h1_int : IntervalIntegrable (fun t => ((S - V) * M t) i j) MeasureTheory.volume 0 T := by
      have hsum := IntervalIntegrable.sum Finset.univ
        (fun k _ => (hint_M k j).const_mul ((S - V) i k))
      have heq : (∑ k : Fin n, fun t => (S - V) i k * M t k j) =
          (fun t => ((S - V) * M t) i j) := by
        ext t; simp [Matrix.mul_apply]
      exact heq ▸ hsum
    have h2_int : IntervalIntegrable (fun t => (M t * (S + V)) i j) MeasureTheory.volume 0 T := by
      have hsum := IntervalIntegrable.sum Finset.univ
        (fun k _ => (hint_M i k).mul_const ((S + V) k j))
      have heq : (∑ k : Fin n, fun t => M t i k * (S + V) k j) =
          (fun t => (M t * (S + V)) i j) := by
        ext t; simp [Matrix.mul_apply]
      exact heq ▸ hsum
    have hint_rhs : IntervalIntegrable
        (fun t => ((S - V) * M t + M t * (S + V)) i j) MeasureTheory.volume 0 T := by
      simpa only [Matrix.add_apply] using h1_int.add h2_int
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_M hint_rhs
    have hM0 : M 0 i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
      simp only [M, hE0, Matrix.transpose_one, one_mul]
    rw [hM0] at hftc
    have hlhs : (S * Q + Q * S + (Q * V - V * Q)) i j =
        2 * B * ∫ t in (0 : ℝ)..T, ((S - V) * M t + M t * (S + V)) i j := by
      have hint_left :
          ∫ t in (0 : ℝ)..T, ((S - V) * M t) i j =
            ∑ k : Fin n, (S - V) i k * ∫ t in (0 : ℝ)..T, M t k j := by
        have hexp : (fun t => ((S - V) * M t) i j) =
            fun t => ∑ k : Fin n, (S - V) i k * M t k j := by
          ext t; rw [Matrix.mul_apply]
        rw [hexp, intervalIntegral.integral_finsetSum (fun k _ => (hint_M k j).const_mul _)]
        refine Finset.sum_congr rfl (fun k _ => intervalIntegral.integral_const_mul _ _)
      have hint_right :
          ∫ t in (0 : ℝ)..T, (M t * (S + V)) i j =
            ∑ k : Fin n, (∫ t in (0 : ℝ)..T, M t i k) * (S + V) k j := by
        have hexp : (fun t => (M t * (S + V)) i j) =
            fun t => ∑ k : Fin n, M t i k * (S + V) k j := by
          ext t; rw [Matrix.mul_apply]
        rw [hexp, intervalIntegral.integral_finsetSum (fun k _ => (hint_M i k).mul_const _)]
        refine Finset.sum_congr rfl (fun k _ => intervalIntegral.integral_mul_const _ _)
      have hadd_eq : (fun t => ((S - V) * M t + M t * (S + V)) i j) =
          fun t => ((S - V) * M t) i j + (M t * (S + V)) i j := by
        ext t; rw [Matrix.add_apply]
      rw [hadd_eq, intervalIntegral.integral_add h1_int h2_int, hint_left, hint_right]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply]
      change (∑ k, S i k * Q k j) + (∑ k, Q i k * S k j) +
          ((∑ k, Q i k * V k j) - (∑ k, V i k * Q k j)) = _
      simp only [Q]
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      have hA : ∑ k : Fin n, 2 * B * ((S i k - V i k) * ∫ t in (0 : ℝ)..T, M t k j) =
          (∑ k : Fin n, S i k * (2 * B * ∫ t in (0 : ℝ)..T, M t k j)) -
          (∑ k : Fin n, V i k * (2 * B * ∫ t in (0 : ℝ)..T, M t k j)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun k _ => by ring)
      have hB : ∑ k : Fin n, 2 * B * ((∫ t in (0 : ℝ)..T, M t i k) * (S k j + V k j)) =
          (∑ k : Fin n, (2 * B * ∫ t in (0 : ℝ)..T, M t i k) * S k j) +
          (∑ k : Fin n, (2 * B * ∫ t in (0 : ℝ)..T, M t i k) * V k j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ => by ring)
      rw [hA, hB]
      ring
    rw [hlhs, hftc]
    simp [M, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  · intro hstat
    ext i
    simp only [Matrix.mulVec, dotProduct, mul_one]
    change (∑ j : Fin n, 2 * B * ∫ t in (0 : ℝ)..T, M t i j) = 2 * B * T
    rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum (fun j _ => hint_M i j)]
    have hsum1 : ∀ t ∈ Set.uIcc (0 : ℝ) T, (∑ j : Fin n, M t i j) = 1 := by
      intro t ht
      rw [Set.uIcc_of_le hT] at ht
      have hprod : ((M t).mulVec (fun _ => 1)) i = 1 := by
        simp only [M]
        rw [← Matrix.mulVec_mulVec, (hstat t ht).1, (hstat t ht).2]
      simpa [Matrix.mulVec, dotProduct] using hprod
    rw [intervalIntegral.integral_congr hsum1, intervalIntegral.integral_const, smul_eq_mul]
    ring

/-- **Theorem 4(ii) (Jacobi Iterated-Commutator Chain and Finite-Dimensional Termination at `L`):**
(1) In any associative `ℝ`-algebra `R` with a two-sided ideal `I` (modeling smoothing operators), if
`S * Q + Q * S + (Q * V - V * Q) = R_rhs` and `X` satisfies `S * X = X * S`, `Q * X - X * Q ∈ I`,
and `R_rhs * X - X * R_rhs ∈ I`, then `Q * (V * X - X * V) - (V * X - X * V) * Q ∈ I`.
(2) Finite-dimensional termination: if `K : Submodule ℝ R` has finite dimension `≤ L` (in particular
`L = d(d+1)/2` for Killing fields) and `adPow V j W ∈ K` for every `0 ≤ j ≤ L`, then
`adPow V j W ∈ Submodule.span ℝ (Set.image (fun m : Fin L => adPow V m.1 W) Set.univ)` for ALL `j : ℕ`
(so the span is an `ad_V`-invariant subspace of `K`). -/
theorem thm_4_jacobi_commutator_chain_and_termination_proved :
    (∀ {R : Type*} [Ring R] (I : TwoSidedIdeal R) (S Q V R_rhs X : R),
      S * Q + Q * S + (Q * V - V * Q) = R_rhs →
      S * X = X * S →
      Q * X - X * Q ∈ I →
      R_rhs * X - X * R_rhs ∈ I →
      Q * (V * X - X * V) - (V * X - X * V) * Q ∈ I) ∧
    (∀ {R : Type*} [Ring R] [Algebra ℝ R] (K : Submodule ℝ R) (L : ℕ)
      [FiniteDimensional ℝ K] (V W : R),
      Module.finrank ℝ K ≤ L →
      (∀ j : ℕ, j ≤ L → adPow V j W ∈ K) →
      ∀ j : ℕ, adPow V j W ∈
        Submodule.span ℝ (Set.range (fun m : Fin L => adPow V m.1 W))) := by
  refine ⟨?_, ?_⟩
  · intro R _ I S Q V R_rhs X hlyap hSX hQX hRX
    have hid : Q * (V * X - X * V) - (V * X - X * V) * Q =
        (R_rhs * X - X * R_rhs) -
          S * (Q * X - X * Q) -
          (Q * X - X * Q) * S -
          (Q * X - X * Q) * V +
          V * (Q * X - X * Q) := by
      rw [← hlyap]
      have h1 : (S * Q + Q * S + (Q * V - V * Q)) * X -
          X * (S * Q + Q * S + (Q * V - V * Q)) =
          S * Q * X + Q * S * X + Q * V * X - V * Q * X -
            (X * S * Q + X * Q * S + X * Q * V - X * V * Q) := by noncomm_ring
      rw [h1]
      have h2 : Q * S * X = Q * X * S := by rw [mul_assoc, hSX, ← mul_assoc]
      have h3 : X * S * Q = S * X * Q := by rw [← hSX]
      rw [h2, h3]
      noncomm_ring
    rw [hid]
    have h1 : S * (Q * X - X * Q) ∈ I := I.mul_mem_left S _ hQX
    have h2 : (Q * X - X * Q) * S ∈ I := I.mul_mem_right _ S hQX
    have h3 : (Q * X - X * Q) * V ∈ I := I.mul_mem_right _ V hQX
    have h4 : V * (Q * X - X * Q) ∈ I := I.mul_mem_left V _ hQX
    exact I.add_mem (I.sub_mem (I.sub_mem (I.sub_mem hRX h1) h2) h3) h4
  · intro R _ _ K L _ V W hdim hmem
    let vec : Fin (L + 1) → K := fun i => ⟨adPow V i.1 W, hmem i.1 (Nat.lt_succ_iff.mp i.2)⟩
    have hnot_li : ¬ LinearIndependent ℝ vec := by
      intro hli
      have hcard := hli.fintype_card_le_finrank
      simp only [Fintype.card_fin] at hcard
      omega
    rw [Fintype.linearIndependent_iff] at hnot_li
    push Not at hnot_li
    obtain ⟨c, hsumK, i₀, hi₀⟩ := hnot_li
    have hsum : ∑ i : Fin (L + 1), c i • adPow V i.1 W = 0 := by
      have h := congrArg Subtype.val hsumK
      simpa [vec] using h
    let nz : Finset (Fin (L + 1)) := Finset.univ.filter (fun i => c i ≠ 0)
    have hnz_nonempty : nz.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
    let kFin : Fin (L + 1) := nz.max' hnz_nonempty
    have hk_mem : kFin ∈ nz := Finset.max'_mem nz hnz_nonempty
    have hck_ne : c kFin ≠ 0 := (Finset.mem_filter.mp hk_mem).2
    have hzero_gt : ∀ i : Fin (L + 1), kFin < i → c i = 0 := by
      intro i hi
      by_contra hci
      have hmem_nz : i ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
      exact not_le_of_gt hi (Finset.le_max' nz i hmem_nz)
    let k : ℕ := kFin.1
    have hk_le : k ≤ L := Nat.lt_succ_iff.mp kFin.2
    let Sk : Submodule ℝ R := Submodule.span ℝ (Set.range (fun m : Fin k => adPow V m.1 W))
    have hadk_mem : adPow V k W ∈ Sk := by
      have hsplit : c kFin • adPow V k W +
          ∑ i ∈ Finset.univ.erase kFin, c i • adPow V i.1 W = 0 := by
        have h := Finset.add_sum_erase Finset.univ (fun i : Fin (L + 1) => c i • adPow V i.1 W)
          (Finset.mem_univ kFin)
        exact h.trans hsum
      have hsolve : adPow V k W =
          -(c kFin)⁻¹ • ∑ i ∈ Finset.univ.erase kFin, c i • adPow V i.1 W := by
        have hneg : c kFin • adPow V k W =
            -(∑ i ∈ Finset.univ.erase kFin, c i • adPow V i.1 W) :=
          eq_neg_of_add_eq_zero_left hsplit
        calc adPow V k W = (c kFin)⁻¹ • (c kFin • adPow V k W) := by
              rw [smul_smul, inv_mul_cancel₀ hck_ne, one_smul]
          _ = (c kFin)⁻¹ • (-(∑ i ∈ Finset.univ.erase kFin, c i • adPow V i.1 W)) := by
              rw [hneg]
          _ = -(c kFin)⁻¹ • ∑ i ∈ Finset.univ.erase kFin, c i • adPow V i.1 W := by
              rw [smul_neg, neg_smul]
      rw [hsolve]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun i hi => ?_))
      have hine : i ≠ kFin := (Finset.mem_erase.mp hi).1
      rcases lt_or_gt_of_ne hine with hlt | hgt
      · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        exact ⟨⟨i.1, hlt⟩, rfl⟩
      · rw [hzero_gt i hgt, zero_smul]
        exact Sk.zero_mem
    let adV : R →ₗ[ℝ] R :=
      { toFun := fun x => V * x - x * V
        map_add' := fun x y => by noncomm_ring
        map_smul' := fun r x => by
          simp only [RingHom.id_apply, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub] }
    have hadV_Sk : ∀ x ∈ Sk, adV x ∈ Sk := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨m, rfl⟩
        have hstep : adV (adPow V m.1 W) = adPow V (m.1 + 1) W := rfl
        rw [hstep]
        by_cases hlt : m.1 + 1 < k
        · exact Submodule.subset_span ⟨⟨m.1 + 1, hlt⟩, rfl⟩
        · have heq : m.1 + 1 = k := by omega
          rw [heq]
          exact hadk_mem
      · simp
      · intro x y _ _ hx' hy'
        rw [map_add]
        exact Sk.add_mem hx' hy'
      · intro r x _ hx'
        rw [map_smul]
        exact Sk.smul_mem r hx'
    have hall_Sk : ∀ j : ℕ, adPow V j W ∈ Sk := by
      intro j
      induction j with
      | zero =>
        by_cases hk0 : 0 < k
        · exact Submodule.subset_span ⟨⟨0, hk0⟩, rfl⟩
        · have hkeq : k = 0 := by omega
          rw [← hkeq]
          exact hadk_mem
      | succ j ih =>
        exact hadV_Sk (adPow V j W) ih
    have hmono : Sk ≤ Submodule.span ℝ (Set.range (fun m : Fin L => adPow V m.1 W)) := by
      refine Submodule.span_mono ?_
      rintro _ ⟨m, rfl⟩
      exact ⟨⟨m.1, lt_of_lt_of_le m.2 hk_le⟩, rfl⟩
    intro j
    exact hmono (hall_Sk j)

/-- **Theorem 4(iii) (Exact Semigroup Conjugation & Full Genealogy Sufficiency):**
If `U(t)` is orthogonal (`U(t)ᵀ * U(t) = 1`), satisfies `U(0) = 1` and `U'(t) = (A + W) U(t) - U(t) A`,
and `E(t)` satisfies `E'(t) = A E(t)`, `E(0) = 1`, then:
(1) `Ẽ(t) := U(t) E(t)` satisfies `Ẽ(0) = 1`, `Ẽ'(t) = (A + W) Ẽ(t)`, and `Ẽ(t)ᵀ * Ẽ(t) = E(t)ᵀ * E(t)`
for all `t` (preserving `Q_T` identically at every age `T > 0`);
(2) For fixed `T, b`, `a ↦ U(T - a) E(b - a) U(T - b)ᵀ` equals `1` at `a = b` and has `-a`-derivative
`(A + W) (U(T - a) E(b - a) U(T - b)ᵀ)` (matching the global pullback law of eq. 11). -/
theorem thm_4_semigroup_conjugation_sufficiency_proved :
    ∀ {n : ℕ} (A W : Matrix (Fin n) (Fin n) ℝ)
      (U E : ℝ → Matrix (Fin n) (Fin n) ℝ),
      U 0 = 1 → E 0 = 1 →
      (∀ t, (U t)ᵀ * U t = 1) →
      (∀ t, U t * (U t)ᵀ = 1) →
      (∀ t i j, HasDerivAt (fun s => U s i j) (((A + W) * U t - U t * A) i j) t) →
      (∀ t i j, HasDerivAt (fun s => E s i j) ((A * E t) i j) t) →
      (∀ t, (U t * E t)ᵀ * (U t * E t) = (E t)ᵀ * E t) ∧
      (∀ t i j, HasDerivAt (fun s => (U s * E s) i j) (((A + W) * (U t * E t)) i j) t) ∧
      (∀ T b : ℝ,
        U (T - b) * E (b - b) * (U (T - b))ᵀ = 1 ∧
        ∀ a i j, HasDerivAt (fun s => (U (T - s) * E (b - s) * (U (T - b))ᵀ) i j)
          (-(((A + W) * (U (T - a) * E (b - a) * (U (T - b))ᵀ)) i j)) a) := by
  intro n A W U E _ hE0 hUtU hUUt hUderiv hEderiv
  refine ⟨?_, ?_, ?_⟩
  · intro t
    calc (U t * E t)ᵀ * (U t * E t)
        = (E t)ᵀ * ((U t)ᵀ * U t) * E t := by rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
      _ = (E t)ᵀ * E t := by rw [hUtU t, mul_one]
  · intro t i j
    have heq : (fun s => (U s * E s) i j) = fun s => ∑ k : Fin n, U s i k * E s k j := by
      ext s; simp [Matrix.mul_apply]
    rw [heq]
    have hd : HasDerivAt (fun s => ∑ k : Fin n, U s i k * E s k j)
        (∑ k : Fin n,
          (((A + W) * U t - U t * A) i k * E t k j + U t i k * (A * E t) k j)) t :=
      HasDerivAt.fun_sum (fun k _ => (hUderiv t i k).mul (hEderiv t k j))
    have hmat :
        (∑ k : Fin n,
          (((A + W) * U t - U t * A) i k * E t k j + U t i k * (A * E t) k j)) =
        ((A + W) * (U t * E t)) i j := by
      rw [Finset.sum_add_distrib]
      have h1 : (∑ k : Fin n, ((A + W) * U t - U t * A) i k * E t k j) =
          (((A + W) * U t - U t * A) * E t) i j := rfl
      have h2 : (∑ k : Fin n, U t i k * (A * E t) k j) =
          (U t * (A * E t)) i j := rfl
      rw [h1, h2, ← Matrix.add_apply, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc,
        sub_add_cancel]
    exact hmat ▸ hd
  · intro T b
    refine ⟨?_, ?_⟩
    · rw [sub_self, hE0, mul_one, hUUt (T - b)]
    · intro a i j
      have hUcomp : ∀ r c, HasDerivAt (fun s => U (T - s) r c)
          (-(((A + W) * U (T - a) - U (T - a) * A) r c)) a := by
        intro r c
        have hsub : HasDerivAt (fun s => T - s) (-1) a := by
          have h := (hasDerivAt_const a T).fun_sub (hasDerivAt_id a)
          have h0 : (0 : ℝ) - 1 = -1 := by ring
          exact h0 ▸ h
        have hcomp : HasDerivAt (fun s => U (T - s) r c)
            (((A + W) * U (T - a) - U (T - a) * A) r c * (-1)) a :=
          HasDerivAt.comp a (hUderiv (T - a) r c) hsub
        have heq : ((A + W) * U (T - a) - U (T - a) * A) r c * (-1) =
            -(((A + W) * U (T - a) - U (T - a) * A) r c) := by ring
        exact heq ▸ hcomp
      have hEcomp : ∀ r c, HasDerivAt (fun s => E (b - s) r c)
          (-((A * E (b - a)) r c)) a := by
        intro r c
        have hsub : HasDerivAt (fun s => b - s) (-1) a := by
          have h := (hasDerivAt_const a b).fun_sub (hasDerivAt_id a)
          have h0 : (0 : ℝ) - 1 = -1 := by ring
          exact h0 ▸ h
        have hcomp : HasDerivAt (fun s => E (b - s) r c)
            ((A * E (b - a)) r c * (-1)) a :=
          HasDerivAt.comp a (hEderiv (b - a) r c) hsub
        have heq : (A * E (b - a)) r c * (-1) = -((A * E (b - a)) r c) := by ring
        exact heq ▸ hcomp
      have hUE : ∀ r c, HasDerivAt (fun s => (U (T - s) * E (b - s)) r c)
          (-(((A + W) * (U (T - a) * E (b - a))) r c)) a := by
        intro r c
        have heq : (fun s => (U (T - s) * E (b - s)) r c) =
            fun s => ∑ k : Fin n, U (T - s) r k * E (b - s) k c := by
          ext s; simp [Matrix.mul_apply]
        rw [heq]
        have hd := HasDerivAt.fun_sum (fun k (_ : k ∈ Finset.univ) => (hUcomp r k).mul (hEcomp k c))
        have hmat :
            (∑ k : Fin n,
              ((-(((A + W) * U (T - a) - U (T - a) * A) r k)) * E (b - a) k c +
                U (T - a) r k * (-((A * E (b - a)) k c)))) =
            -(((A + W) * (U (T - a) * E (b - a))) r c) := by
          have hneg : ∀ k : Fin n,
              (-(((A + W) * U (T - a) - U (T - a) * A) r k)) * E (b - a) k c +
                U (T - a) r k * (-((A * E (b - a)) k c)) =
              -((((A + W) * U (T - a) - U (T - a) * A) r k) * E (b - a) k c +
                U (T - a) r k * ((A * E (b - a)) k c)) := fun k => by ring
          simp_rw [hneg, Finset.sum_neg_distrib, Finset.sum_add_distrib]
          have h1 : (∑ k : Fin n, ((A + W) * U (T - a) - U (T - a) * A) r k * E (b - a) k c) =
              (((A + W) * U (T - a) - U (T - a) * A) * E (b - a)) r c := rfl
          have h2 : (∑ k : Fin n, U (T - a) r k * (A * E (b - a)) k c) =
              (U (T - a) * (A * E (b - a))) r c := rfl
          rw [h1, h2, ← Matrix.add_apply, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc,
            sub_add_cancel]
        exact hmat ▸ hd
      have heq : (fun s => (U (T - s) * E (b - s) * (U (T - b))ᵀ) i j) =
          fun s => ∑ k : Fin n, (U (T - s) * E (b - s)) i k * (U (T - b))ᵀ k j := by
        ext s; simp [Matrix.mul_apply]
      rw [heq]
      have hd := HasDerivAt.fun_sum (fun k (_ : k ∈ Finset.univ) =>
        (hUE i k).mul_const ((U (T - b))ᵀ k j))
      have hmat :
          (∑ k : Fin n,
            (-(((A + W) * (U (T - a) * E (b - a))) i k)) * (U (T - b))ᵀ k j) =
          -(((A + W) * (U (T - a) * E (b - a) * (U (T - b))ᵀ)) i j) := by
        simp_rw [neg_mul, Finset.sum_neg_distrib]
        congr 1
        have h1 : (∑ k : Fin n, ((A + W) * (U (T - a) * E (b - a))) i k * (U (T - b))ᵀ k j) =
            (((A + W) * (U (T - a) * E (b - a))) * (U (T - b))ᵀ) i j := rfl
        rw [h1, Matrix.mul_assoc]
      exact hmat ▸ hd

/-! ## Example 5.1: Flat-Torus Shear Commutators & Exact Fourth-Order Coefficient -/

/-- **Example 5.1 (Decisive Flat-Torus Shear-Bracket Control):**
On `𝕋²` with `V = γ sin(y) ∂_x`, `W₁ = ∂_x`, `W₂ = ∂_y`:
(1) `[V, W₁] f = 0` identically on smooth functions (so `W₁ = ∂_x` passes the entire `ad_V^j` chain).
(2) `[V, W₂] f = -γ cos(y) ∂_x f`, whose symmetric Killing tensor off-diagonal component
`(1/2) ∂_y(-γ cos y) = (γ / 2) sin y` is strictly nonzero at `y = π / 2` whenever `γ ≠ 0`
(so `[V, W₂]` is NOT a Killing field of `D₀⁻¹ I`). -/
theorem ex_5_1_torus_shear_commutators_proved :
    ∀ (γ : ℝ),
      (∀ (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ),
        DifferentiableAt ℝ (fun x => dxOp f (x, p.2)) p.1 →
        commOp (shearOp γ) dxOp f p = 0) ∧
      (∀ (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ),
        HasDerivAt (fun y => dxOp f (p.1, y)) (dyOp (dxOp f) p) p.2 →
        dxOp (dyOp f) p = dyOp (dxOp f) p →
        commOp (shearOp γ) dyOp f p = -(γ * Real.cos p.2) * dxOp f p) ∧
      (∀ y : ℝ, HasDerivAt (fun s => -(γ * Real.cos s)) (γ * Real.sin y) y) ∧
      (γ ≠ 0 → (γ / 2) * Real.sin (Real.pi / 2) ≠ 0) := by
  intro γ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f p hdiff
    simp only [commOp, shearOp, dxOp]
    have hmul : deriv (fun x => γ * Real.sin p.2 * deriv (fun x' => f (x', p.2)) x) p.1 =
        γ * Real.sin p.2 * deriv (fun x => deriv (fun x' => f (x', p.2)) x) p.1 :=
      deriv_const_mul (γ * Real.sin p.2) hdiff
    rw [hmul, sub_self]
  · intro f p hdy hcomm
    simp only [commOp, shearOp, dyOp]
    have hsin : HasDerivAt (fun y => γ * Real.sin y) (γ * Real.cos p.2) p.2 :=
      (Real.hasDerivAt_sin p.2).const_mul γ
    have hprod : HasDerivAt (fun y => γ * Real.sin y * dxOp f (p.1, y))
        (γ * Real.cos p.2 * dxOp f p + γ * Real.sin p.2 * dyOp (dxOp f) p) p.2 :=
      hsin.mul hdy
    have hderiv : deriv (fun y => γ * Real.sin y * dxOp f (p.1, y)) p.2 =
        γ * Real.cos p.2 * dxOp f p + γ * Real.sin p.2 * dyOp (dxOp f) p := hprod.deriv
    have hdx_eq : deriv (fun x => deriv (fun y => f (x, y)) p.2) p.1 = dyOp (dxOp f) p := hcomm
    change γ * Real.sin p.2 * dxOp (dyOp f) p -
        deriv (fun y => γ * Real.sin y * dxOp f (p.1, y)) p.2 =
      -(γ * Real.cos p.2) * dxOp f p
    rw [hderiv, hcomm]
    ring
  · intro y
    have h := ((Real.hasDerivAt_cos y).const_mul γ).neg
    have heq : -(γ * -Real.sin y) = γ * Real.sin y := by ring
    exact heq ▸ h
  · intro hγ
    rw [Real.sin_pi_div_two, mul_one]
    exact div_ne_zero hγ two_ne_zero

/-! ### Trigonometric Polynomial Engine for Example 5.1 Fourth-Order Coefficient -/

/-- Trigonometric polynomial in `y` of frequency at most 3. -/
private structure YPoly where
  c0 : ℝ
  c1 : ℝ
  s1 : ℝ
  c2 : ℝ
  s2 : ℝ
  c3 : ℝ
  s3 : ℝ

private def YPoly.zero : YPoly := ⟨0, 0, 0, 0, 0, 0, 0⟩

private def YPoly.add (p q : YPoly) : YPoly :=
  ⟨p.c0 + q.c0, p.c1 + q.c1, p.s1 + q.s1, p.c2 + q.c2, p.s2 + q.s2, p.c3 + q.c3, p.s3 + q.s3⟩

private def YPoly.sub (p q : YPoly) : YPoly :=
  ⟨p.c0 - q.c0, p.c1 - q.c1, p.s1 - q.s1, p.c2 - q.c2, p.s2 - q.s2, p.c3 - q.c3, p.s3 - q.s3⟩

private def YPoly.neg (p : YPoly) : YPoly :=
  ⟨-p.c0, -p.c1, -p.s1, -p.c2, -p.s2, -p.c3, -p.s3⟩

private def YPoly.smul (r : ℝ) (p : YPoly) : YPoly :=
  ⟨r * p.c0, r * p.c1, r * p.s1, r * p.c2, r * p.s2, r * p.c3, r * p.s3⟩

private def YPoly.derivY (p : YPoly) : YPoly :=
  ⟨0, p.s1, -p.c1, 2 * p.s2, -2 * p.c2, 3 * p.s3, -3 * p.c3⟩

private def YPoly.mulSin (p : YPoly) : YPoly :=
  ⟨p.s1 / 2, p.s2 / 2, p.c0 - p.c2 / 2, -p.s1 / 2, p.c1 / 2, -p.s2 / 2, p.c2 / 2⟩

private def YPoly.degLe2 (p : YPoly) : Prop := p.c3 = 0 ∧ p.s3 = 0

private def YPoly.eval (p : YPoly) (y : ℝ) : ℝ :=
  p.c0 + p.c1 * Real.cos y + p.s1 * Real.sin y +
    p.c2 * Real.cos (2 * y) + p.s2 * Real.sin (2 * y) +
    p.c3 * Real.cos (3 * y) + p.s3 * Real.sin (3 * y)

private lemma YPoly.eval_add (p q : YPoly) (y : ℝ) :
    (p.add q).eval y = p.eval y + q.eval y := by
  simp only [YPoly.add, YPoly.eval]; ring

private lemma YPoly.eval_sub (p q : YPoly) (y : ℝ) :
    (p.sub q).eval y = p.eval y - q.eval y := by
  simp only [YPoly.sub, YPoly.eval]; ring

private lemma YPoly.eval_neg (p : YPoly) (y : ℝ) :
    p.neg.eval y = -p.eval y := by
  simp only [YPoly.neg, YPoly.eval]; ring

private lemma YPoly.eval_smul (r : ℝ) (p : YPoly) (y : ℝ) :
    (p.smul r).eval y = r * p.eval y := by
  simp only [YPoly.smul, YPoly.eval]; ring

private lemma YPoly.hasDerivAt_eval (p : YPoly) (y : ℝ) :
    HasDerivAt p.eval (p.derivY.eval y) y := by
  have h1c : HasDerivAt (fun t => p.c1 * Real.cos t) (p.c1 * (-Real.sin y)) y :=
    (Real.hasDerivAt_cos y).const_mul p.c1
  have h1s : HasDerivAt (fun t => p.s1 * Real.sin t) (p.s1 * Real.cos y) y :=
    (Real.hasDerivAt_sin y).const_mul p.s1
  have h2t : HasDerivAt (fun t => 2 * t) 2 y := by
    simpa using (hasDerivAt_id y).const_mul (2 : ℝ)
  have h2c : HasDerivAt (fun t => p.c2 * Real.cos (2 * t)) (p.c2 * (-Real.sin (2 * y) * 2)) y :=
    ((Real.hasDerivAt_cos (2 * y)).comp y h2t).const_mul p.c2
  have h2s : HasDerivAt (fun t => p.s2 * Real.sin (2 * t)) (p.s2 * (Real.cos (2 * y) * 2)) y :=
    ((Real.hasDerivAt_sin (2 * y)).comp y h2t).const_mul p.s2
  have h3t : HasDerivAt (fun t => 3 * t) 3 y := by
    simpa using (hasDerivAt_id y).const_mul (3 : ℝ)
  have h3c : HasDerivAt (fun t => p.c3 * Real.cos (3 * t)) (p.c3 * (-Real.sin (3 * y) * 3)) y :=
    ((Real.hasDerivAt_cos (3 * y)).comp y h3t).const_mul p.c3
  have h3s : HasDerivAt (fun t => p.s3 * Real.sin (3 * t)) (p.s3 * (Real.cos (3 * y) * 3)) y :=
    ((Real.hasDerivAt_sin (3 * y)).comp y h3t).const_mul p.s3
  have hall := (((((hasDerivAt_const y p.c0).add h1c).add h1s).add h2c).add h2s).add h3c |>.add h3s
  have heq : 0 + p.c1 * -Real.sin y + p.s1 * Real.cos y +
      p.c2 * (-Real.sin (2 * y) * 2) + p.s2 * (Real.cos (2 * y) * 2) +
      p.c3 * (-Real.sin (3 * y) * 3) + p.s3 * (Real.cos (3 * y) * 3) =
      p.derivY.eval y := by
    simp only [YPoly.derivY, YPoly.eval]; ring
  exact heq ▸ hall

private lemma YPoly.eval_mulSin (p : YPoly) (hp : p.degLe2) (y : ℝ) :
    p.mulSin.eval y = Real.sin y * p.eval y := by
  rcases hp with ⟨hc3, hs3⟩
  simp only [YPoly.mulSin, YPoly.eval, hc3, hs3, zero_mul, add_zero]
  have hsin2 : Real.sin (2 * y) = 2 * Real.sin y * Real.cos y := Real.sin_two_mul y
  have hcos2 : Real.cos (2 * y) = 1 - 2 * Real.sin y ^ 2 := by
    rw [Real.cos_two_mul']
    nlinarith [Real.sin_sq_add_cos_sq y]
  have hsin3 : Real.sin (3 * y) = Real.sin (2 * y) * Real.cos y + Real.cos (2 * y) * Real.sin y := by
    have : 3 * y = 2 * y + y := by ring
    rw [this, Real.sin_add]
  have hcos3 : Real.cos (3 * y) = Real.cos (2 * y) * Real.cos y - Real.sin (2 * y) * Real.sin y := by
    have : 3 * y = 2 * y + y := by ring
    rw [this, Real.cos_add]
  have hsc : Real.sin y ^ 2 + Real.cos y ^ 2 = 1 := Real.sin_sq_add_cos_sq y
  rw [hsin3, hcos3, hsin2, hcos2]
  have hdiff :
      p.s1 / 2 + p.s2 / 2 * Real.cos y + (p.c0 - p.c2 / 2) * Real.sin y +
          -p.s1 / 2 * (1 - 2 * Real.sin y ^ 2) + p.c1 / 2 * (2 * Real.sin y * Real.cos y) +
        -p.s2 / 2 * ((1 - 2 * Real.sin y ^ 2) * Real.cos y -
          2 * Real.sin y * Real.cos y * Real.sin y) +
      p.c2 / 2 * (2 * Real.sin y * Real.cos y * Real.cos y +
        (1 - 2 * Real.sin y ^ 2) * Real.sin y) -
      Real.sin y * (p.c0 + p.c1 * Real.cos y + p.s1 * Real.sin y +
        p.c2 * (1 - 2 * Real.sin y ^ 2) + p.s2 * (2 * Real.sin y * Real.cos y)) =
      p.c2 * Real.sin y * (Real.sin y ^ 2 + Real.cos y ^ 2 - 1) := by ring
  rw [hsc, sub_self, mul_zero] at hdiff
  linarith

/-- First-harmonic `x`-mode state `a(y) sin x + b(y) cos x` with degree-≤3 `y`-polynomials. -/
private structure TorusState where
  a : YPoly
  b : YPoly

private def TorusState.eval (st : TorusState) (p : ℝ × ℝ) : ℝ :=
  st.a.eval p.2 * Real.sin p.1 + st.b.eval p.2 * Real.cos p.1

private def TorusState.add (s₁ s₂ : TorusState) : TorusState :=
  ⟨s₁.a.add s₂.a, s₁.b.add s₂.b⟩

private def TorusState.sub (s₁ s₂ : TorusState) : TorusState :=
  ⟨s₁.a.sub s₂.a, s₁.b.sub s₂.b⟩

private def TorusState.smul (r : ℝ) (st : TorusState) : TorusState :=
  ⟨st.a.smul r, st.b.smul r⟩

private def TorusState.dx (st : TorusState) : TorusState :=
  ⟨st.b.neg, st.a⟩

private def TorusState.dy (st : TorusState) : TorusState :=
  ⟨st.a.derivY, st.b.derivY⟩

private def TorusState.laplace (D0 : ℝ) (st : TorusState) : TorusState :=
  ⟨(st.a.derivY.derivY.sub st.a).smul (D0 / 2), (st.b.derivY.derivY.sub st.b).smul (D0 / 2)⟩

private def TorusState.shear (γ : ℝ) (st : TorusState) : TorusState :=
  ⟨st.b.neg.mulSin.smul γ, st.a.mulSin.smul γ⟩

private def TorusState.degLe2 (st : TorusState) : Prop :=
  st.a.degLe2 ∧ st.b.degLe2

private lemma TorusState.eval_add (s₁ s₂ : TorusState) (p : ℝ × ℝ) :
    (s₁.add s₂).eval p = s₁.eval p + s₂.eval p := by
  simp only [TorusState.add, TorusState.eval, YPoly.eval_add]; ring

private lemma TorusState.eval_sub (s₁ s₂ : TorusState) (p : ℝ × ℝ) :
    (s₁.sub s₂).eval p = s₁.eval p - s₂.eval p := by
  simp only [TorusState.sub, TorusState.eval, YPoly.eval_sub]; ring

private lemma TorusState.eval_smul (r : ℝ) (st : TorusState) (p : ℝ × ℝ) :
    (st.smul r).eval p = r * st.eval p := by
  simp only [TorusState.smul, TorusState.eval, YPoly.eval_smul]; ring

private lemma TorusState.dxOp_eval (st : TorusState) :
    dxOp st.eval = st.dx.eval := by
  funext p
  simp only [dxOp, TorusState.eval, TorusState.dx, YPoly.eval_neg]
  have hd : HasDerivAt (fun x => st.a.eval p.2 * Real.sin x + st.b.eval p.2 * Real.cos x)
      (st.a.eval p.2 * Real.cos p.1 + st.b.eval p.2 * (-Real.sin p.1)) p.1 :=
    ((Real.hasDerivAt_sin p.1).const_mul _).add ((Real.hasDerivAt_cos p.1).const_mul _)
  rw [hd.deriv]
  ring

private lemma TorusState.dyOp_eval (st : TorusState) :
    dyOp st.eval = st.dy.eval := by
  funext p
  simp only [dyOp, TorusState.eval, TorusState.dy]
  have hd : HasDerivAt (fun y => st.a.eval y * Real.sin p.1 + st.b.eval y * Real.cos p.1)
      (st.a.derivY.eval p.2 * Real.sin p.1 + st.b.derivY.eval p.2 * Real.cos p.1) p.2 :=
    ((st.a.hasDerivAt_eval p.2).mul_const _).add ((st.b.hasDerivAt_eval p.2).mul_const _)
  exact hd.deriv

private lemma TorusState.laplaceOp_eval (D0 : ℝ) (st : TorusState) :
    laplaceOp D0 st.eval = (st.laplace D0).eval := by
  funext p
  simp only [laplaceOp, TorusState.dxOp_eval, TorusState.dyOp_eval, TorusState.laplace,
    TorusState.dx, TorusState.dy, TorusState.eval, YPoly.eval_smul, YPoly.eval_sub, YPoly.eval_neg]
  ring

private lemma TorusState.shearOp_eval (γ : ℝ) (st : TorusState) (hdeg : st.degLe2) :
    shearOp γ st.eval = (st.shear γ).eval := by
  funext p
  simp only [shearOp, TorusState.dxOp_eval, TorusState.shear, TorusState.dx, TorusState.eval,
    YPoly.eval_smul]
  have hneg_deg : st.b.neg.degLe2 := ⟨by simp [YPoly.neg, hdeg.2.1], by simp [YPoly.neg, hdeg.2.2]⟩
  rw [st.b.neg.eval_mulSin hneg_deg p.2, st.a.eval_mulSin hdeg.1 p.2, YPoly.eval_neg]
  ring

/-! ### Exact `𝕋²` Trigonometric Integrals -/

private lemma int_cos_mul_sin_two_pi :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t * Real.sin t = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s => (Real.sin s * Real.sin s) / 2) (Real.cos t * Real.sin t) t := by
    intro t _
    have h := ((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_sin t)).div_const 2
    have heq : (Real.cos t * Real.sin t + Real.sin t * Real.cos t) / 2 =
        Real.cos t * Real.sin t := by ring
    exact heq ▸ h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_cos.mul Real.continuous_sin).intervalIntegrable _ _)]
  simp [Real.sin_two_pi, Real.sin_zero]

private lemma int_cos_sq_two_pi :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t * Real.cos t = Real.pi := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s => s / 2 + Real.sin (2 * s) / 4) (Real.cos t * Real.cos t) t := by
    intro t _
    have h1 : HasDerivAt (fun s => s / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
    have h2t : HasDerivAt (fun s => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun s => Real.sin (2 * s) / 4) (Real.cos (2 * t) * 2 / 4) t :=
      ((Real.hasDerivAt_sin (2 * t)).comp t h2t).div_const 4
    have hsum := h1.add h2
    have heq : 1 / 2 + Real.cos (2 * t) * 2 / 4 = Real.cos t * Real.cos t := by
      rw [Real.cos_two_mul]
      ring
    exact heq ▸ hsum
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_cos.mul Real.continuous_cos).intervalIntegrable _ _)]
  have h4pi : Real.sin (2 * (2 * Real.pi)) = 0 := by
    have : 2 * (2 * Real.pi) = ((4 : ℕ) : ℝ) * Real.pi := by push_cast; ring
    rw [this, Real.sin_nat_mul_pi]
  simp [h4pi, Real.sin_zero]

private lemma int_cos_mul_cos_two_pi (k : ℕ) (hk : 2 ≤ k) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t * Real.cos ((k : ℝ) * t) = 0 := by
  let a : ℝ := (k : ℝ) + 1
  let b : ℝ := (k : ℝ) - 1
  have ha : a ≠ 0 := by positivity
  have hb : b ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    simp only [b]; linarith
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s => Real.sin (a * s) / (2 * a) + Real.sin (b * s) / (2 * b))
        (Real.cos t * Real.cos ((k : ℝ) * t)) t := by
    intro t _
    have h1t : HasDerivAt (fun s => a * s) a t := by simpa using (hasDerivAt_id t).const_mul a
    have h2t : HasDerivAt (fun s => b * s) b t := by simpa using (hasDerivAt_id t).const_mul b
    have h1 := ((Real.hasDerivAt_sin (a * t)).comp t h1t).div_const (2 * a)
    have h2 := ((Real.hasDerivAt_sin (b * t)).comp t h2t).div_const (2 * b)
    have hsum := h1.add h2
    have htrig : Real.cos (a * t) * a / (2 * a) + Real.cos (b * t) * b / (2 * b) =
        Real.cos t * Real.cos ((k : ℝ) * t) := by
      have ha' : Real.cos (a * t) * a / (2 * a) = Real.cos (a * t) / 2 := by field_simp [ha]
      have hb' : Real.cos (b * t) * b / (2 * b) = Real.cos (b * t) / 2 := by field_simp [hb]
      rw [ha', hb']
      have hpa : a * t = (k : ℝ) * t + t := by simp only [a]; ring
      have hpb : b * t = (k : ℝ) * t - t := by simp only [b]; ring
      rw [hpa, hpb, Real.cos_add, Real.cos_sub]
      ring
    exact htrig ▸ hsum
  have hcont : Continuous (fun t => Real.cos t * Real.cos ((k : ℝ) * t)) :=
    Real.continuous_cos.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
  have hsa : Real.sin (a * (2 * Real.pi)) = 0 := by
    have : a * (2 * Real.pi) = ((2 * (k + 1) : ℕ) : ℝ) * Real.pi := by simp only [a]; push_cast; ring
    rw [this, Real.sin_nat_mul_pi]
  have hsb : Real.sin (b * (2 * Real.pi)) = 0 := by
    have : b * (2 * Real.pi) = ((2 * (k - 1) : ℕ) : ℝ) * Real.pi := by
      simp only [b]; rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
    rw [this, Real.sin_nat_mul_pi]
  simp [hsa, hsb]

private lemma int_cos_mul_sin_two_pi_k (k : ℕ) (hk : 2 ≤ k) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t * Real.sin ((k : ℝ) * t) = 0 := by
  let a : ℝ := (k : ℝ) + 1
  let b : ℝ := (k : ℝ) - 1
  have ha : a ≠ 0 := by positivity
  have hb : b ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    simp only [b]; linarith
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s => -(Real.cos (a * s) / (2 * a)) - Real.cos (b * s) / (2 * b))
        (Real.cos t * Real.sin ((k : ℝ) * t)) t := by
    intro t _
    have h1t : HasDerivAt (fun s => a * s) a t := by simpa using (hasDerivAt_id t).const_mul a
    have h2t : HasDerivAt (fun s => b * s) b t := by simpa using (hasDerivAt_id t).const_mul b
    have h1 := (((Real.hasDerivAt_cos (a * t)).comp t h1t).div_const (2 * a)).neg
    have h2 := ((Real.hasDerivAt_cos (b * t)).comp t h2t).div_const (2 * b)
    have hsub := h1.sub h2
    have htrig : -(-Real.sin (a * t) * a / (2 * a)) - -Real.sin (b * t) * b / (2 * b) =
        Real.cos t * Real.sin ((k : ℝ) * t) := by
      have ha' : -(-Real.sin (a * t) * a / (2 * a)) = Real.sin (a * t) / 2 := by field_simp [ha]
      have hb' : -(-Real.sin (b * t) * b / (2 * b)) = Real.sin (b * t) / 2 := by field_simp [hb]
      have : -(-Real.sin (a * t) * a / (2 * a)) - -Real.sin (b * t) * b / (2 * b) =
          Real.sin (a * t) / 2 + Real.sin (b * t) / 2 := by
        rw [ha', sub_eq_add_neg, hb']
      rw [this]
      have hpa : a * t = (k : ℝ) * t + t := by simp only [a]; ring
      have hpb : b * t = (k : ℝ) * t - t := by simp only [b]; ring
      rw [hpa, hpb, Real.sin_add, Real.sin_sub]
      ring
    exact htrig ▸ hsub
  have hcont : Continuous (fun t => Real.cos t * Real.sin ((k : ℝ) * t)) :=
    Real.continuous_cos.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
  have hca : Real.cos (a * (2 * Real.pi)) = 1 := by
    have : a * (2 * Real.pi) = ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by simp only [a]; push_cast; ring
    rw [this, Real.cos_nat_mul_two_pi]
  have hcb : Real.cos (b * (2 * Real.pi)) = 1 := by
    have : b * (2 * Real.pi) = ((k - 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      simp only [b]; rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [this, Real.cos_nat_mul_two_pi]
  simp [hca, hcb]

private lemma int_cos_two_pi :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => Real.hasDerivAt_sin t)
    (Real.continuous_cos.intervalIntegrable _ _), Real.sin_two_pi, Real.sin_zero, sub_self]

private lemma int_cos_mul_YPoly (p : YPoly) :
    ∫ y in (0 : ℝ)..(2 * Real.pi), Real.cos y * p.eval y = Real.pi * p.c1 := by
  have hcont : ∀ (c : ℝ) (f : ℝ → ℝ), Continuous f →
      IntervalIntegrable (fun y => c * (Real.cos y * f y)) MeasureTheory.volume 0 (2 * Real.pi) :=
    fun c f hf => (continuous_const.mul (Real.continuous_cos.mul hf)).intervalIntegrable _ _
  have hexp : (fun y => Real.cos y * p.eval y) = fun y =>
      ((((((p.c0 * (Real.cos y * 1) +
        p.c1 * (Real.cos y * Real.cos y)) +
        p.s1 * (Real.cos y * Real.sin y)) +
        p.c2 * (Real.cos y * Real.cos ((2 : ℕ) * y))) +
        p.s2 * (Real.cos y * Real.sin ((2 : ℕ) * y))) +
        p.c3 * (Real.cos y * Real.cos ((3 : ℕ) * y))) +
        p.s3 * (Real.cos y * Real.sin ((3 : ℕ) * y))) := by
    funext y
    simp only [YPoly.eval, Nat.cast_ofNat]
    ring
  rw [hexp]
  have i0 := hcont p.c0 (fun _ => 1) continuous_const
  have i1 := hcont p.c1 Real.cos Real.continuous_cos
  have i2 := hcont p.s1 Real.sin Real.continuous_sin
  have i3 := hcont p.c2 (fun y => Real.cos ((2 : ℕ) * y))
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have i4 := hcont p.s2 (fun y => Real.sin ((2 : ℕ) * y))
    (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have i5 := hcont p.c3 (fun y => Real.cos ((3 : ℕ) * y))
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have i6 := hcont p.s3 (fun y => Real.sin ((3 : ℕ) * y))
    (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_add (((((i0.add i1).add i2).add i3).add i4).add i5) i6,
      intervalIntegral.integral_add ((((i0.add i1).add i2).add i3).add i4) i5,
      intervalIntegral.integral_add (((i0.add i1).add i2).add i3) i4,
      intervalIntegral.integral_add ((i0.add i1).add i2) i3,
      intervalIntegral.integral_add (i0.add i1) i2,
      intervalIntegral.integral_add i0 i1]
  simp only [intervalIntegral.integral_const_mul, mul_one,
    int_cos_two_pi, int_cos_sq_two_pi, int_cos_mul_sin_two_pi,
    int_cos_mul_cos_two_pi 2 (by norm_num), int_cos_mul_sin_two_pi_k 2 (by norm_num),
    int_cos_mul_cos_two_pi 3 (by norm_num), int_cos_mul_sin_two_pi_k 3 (by norm_num)]
  ring

private lemma torusInner_g_evalState (st : TorusState) :
    torusInner (fun p => Real.cos p.1 * Real.cos p.2) st.eval = st.b.c1 / 4 := by
  simp only [torusInner, TorusState.eval]
  have hinner : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..(2 * Real.pi),
        Real.cos x * Real.cos y * (st.a.eval y * Real.sin x + st.b.eval y * Real.cos x)) =
      (Real.cos x * Real.sin x) * (Real.pi * st.a.c1) +
        (Real.cos x * Real.cos x) * (Real.pi * st.b.c1) := by
    intro x
    have hfun : (fun y => Real.cos x * Real.cos y *
        (st.a.eval y * Real.sin x + st.b.eval y * Real.cos x)) =
        fun y => (Real.cos x * Real.sin x) * (Real.cos y * st.a.eval y) +
          (Real.cos x * Real.cos x) * (Real.cos y * st.b.eval y) := by
      funext y; ring
    rw [hfun]
    have hcontA : Continuous st.a.eval := continuous_iff_continuousAt.mpr
      (fun y => (st.a.hasDerivAt_eval y).continuousAt)
    have hcontB : Continuous st.b.eval := continuous_iff_continuousAt.mpr
      (fun y => (st.b.hasDerivAt_eval y).continuousAt)
    have hiA : IntervalIntegrable (fun y => (Real.cos x * Real.sin x) * (Real.cos y * st.a.eval y))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Real.continuous_cos.mul hcontA)).intervalIntegrable _ _
    have hiB : IntervalIntegrable (fun y => (Real.cos x * Real.cos x) * (Real.cos y * st.b.eval y))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Real.continuous_cos.mul hcontB)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hiA hiB,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      int_cos_mul_YPoly st.a, int_cos_mul_YPoly st.b]
  simp_rw [hinner]
  have hi1 : IntervalIntegrable (fun x => (Real.cos x * Real.sin x) * (Real.pi * st.a.c1))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((Real.continuous_cos.mul Real.continuous_sin).mul continuous_const).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x => (Real.cos x * Real.cos x) * (Real.pi * st.b.c1))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((Real.continuous_cos.mul Real.continuous_cos).mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    int_cos_mul_sin_two_pi, int_cos_sq_two_pi]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-! ### Symbolic State-Transition Operators for `V`, `V + W₁`, `V + W₂` -/

private def stPlusV (D0 γ : ℝ) (st : TorusState) : TorusState :=
  (st.laplace D0).add (st.shear γ)

private def stMinusV (D0 γ : ℝ) (st : TorusState) : TorusState :=
  (st.laplace D0).sub (st.shear γ)

private def stPlusV1 (D0 γ : ℝ) (st : TorusState) : TorusState :=
  (st.laplace D0).add ((st.shear γ).add st.dx)

private def stMinusV1 (D0 γ : ℝ) (st : TorusState) : TorusState :=
  (st.laplace D0).sub ((st.shear γ).add st.dx)

private def stPlusV2 (D0 γ : ℝ) (st : TorusState) : TorusState :=
  (st.laplace D0).add ((st.shear γ).add st.dy)

private def stMinusV2 (D0 γ : ℝ) (st : TorusState) : TorusState :=
  (st.laplace D0).sub ((st.shear γ).add st.dy)

private lemma stPlusV_eval (D0 γ : ℝ) (st : TorusState) (h : st.degLe2) :
    (fun q => laplaceOp D0 st.eval q + shearOp γ st.eval q) = (stPlusV D0 γ st).eval := by
  funext q
  rw [TorusState.laplaceOp_eval, TorusState.shearOp_eval γ st h, stPlusV, TorusState.eval_add]

private lemma stMinusV_eval (D0 γ : ℝ) (st : TorusState) (h : st.degLe2) :
    (fun q => laplaceOp D0 st.eval q - shearOp γ st.eval q) = (stMinusV D0 γ st).eval := by
  funext q
  rw [TorusState.laplaceOp_eval, TorusState.shearOp_eval γ st h, stMinusV, TorusState.eval_sub]

private lemma stPlusV1_eval (D0 γ : ℝ) (st : TorusState) (h : st.degLe2) :
    (fun q => laplaceOp D0 st.eval q + (shearOp γ st.eval q + dxOp st.eval q)) =
      (stPlusV1 D0 γ st).eval := by
  funext q
  rw [TorusState.laplaceOp_eval, TorusState.shearOp_eval γ st h, TorusState.dxOp_eval,
    stPlusV1, TorusState.eval_add, TorusState.eval_add]

private lemma stMinusV1_eval (D0 γ : ℝ) (st : TorusState) (h : st.degLe2) :
    (fun q => laplaceOp D0 st.eval q - (shearOp γ st.eval q + dxOp st.eval q)) =
      (stMinusV1 D0 γ st).eval := by
  funext q
  rw [TorusState.laplaceOp_eval, TorusState.shearOp_eval γ st h, TorusState.dxOp_eval,
    stMinusV1, TorusState.eval_sub, TorusState.eval_add]

private lemma stPlusV2_eval (D0 γ : ℝ) (st : TorusState) (h : st.degLe2) :
    (fun q => laplaceOp D0 st.eval q + (shearOp γ st.eval q + dyOp st.eval q)) =
      (stPlusV2 D0 γ st).eval := by
  funext q
  rw [TorusState.laplaceOp_eval, TorusState.shearOp_eval γ st h, TorusState.dyOp_eval,
    stPlusV2, TorusState.eval_add, TorusState.eval_add]

private lemma stMinusV2_eval (D0 γ : ℝ) (st : TorusState) (h : st.degLe2) :
    (fun q => laplaceOp D0 st.eval q - (shearOp γ st.eval q + dyOp st.eval q)) =
      (stMinusV2 D0 γ st).eval := by
  funext q
  rw [TorusState.laplaceOp_eval, TorusState.shearOp_eval γ st h, TorusState.dyOp_eval,
    stMinusV2, TorusState.eval_sub, TorusState.eval_add]

private def stSinX : TorusState :=
  ⟨⟨1, 0, 0, 0, 0, 0, 0⟩, YPoly.zero⟩

private lemma stSinX_eval : stSinX.eval = fun p : ℝ × ℝ => Real.sin p.1 := by
  funext p
  simp [stSinX, TorusState.eval, YPoly.eval, YPoly.zero]

private def iterSt (op : TorusState → TorusState) : ℕ → TorusState → TorusState
  | 0, st => st
  | n + 1, st => op (iterSt op n st)

private def pairCoeffSt (opM opP : TorusState → TorusState) (B : ℝ) (k : ℕ)
    (st : TorusState) : TorusState :=
  match k with
  | 0 => (st.smul 1).smul (2 * B / 1)
  | 1 => ((iterSt opP 1 st).add (iterSt opM 1 st)).smul (2 * B / 2)
  | 2 => ((((iterSt opP 2 st).smul (2 : ℝ)⁻¹).add (iterSt opM 1 (iterSt opP 1 st))).add
      ((iterSt opM 2 st).smul (2 : ℝ)⁻¹)).smul (2 * B / 3)
  | 3 => (((((iterSt opP 3 st).smul (6 : ℝ)⁻¹).add
      ((iterSt opM 1 (iterSt opP 2 st)).smul (2 : ℝ)⁻¹)).add
      ((iterSt opM 2 (iterSt opP 1 st)).smul (2 : ℝ)⁻¹)).add
      ((iterSt opM 3 st).smul (6 : ℝ)⁻¹)).smul (2 * B / 4)
  | _ => ⟨YPoly.zero, YPoly.zero⟩

private lemma degLe2_step0 : stSinX.degLe2 := by
  simp [TorusState.degLe2, YPoly.degLe2, stSinX, YPoly.zero]

private lemma eval_pairCoeffSt
    (opM_fn opP_fn : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ))
    (opM_st opP_st : TorusState → TorusState)
    (hM : ∀ st : TorusState, st.degLe2 → opM_fn st.eval = (opM_st st).eval)
    (hP : ∀ st : TorusState, st.degLe2 → opP_fn st.eval = (opP_st st).eval)
    (hP1 : (opP_st stSinX).degLe2)
    (hM1 : (opM_st stSinX).degLe2)
    (hP2 : (opP_st (opP_st stSinX)).degLe2)
    (hM2 : (opM_st (opM_st stSinX)).degLe2)
    (hMP : (opM_st (opP_st stSinX)).degLe2)
    (S A : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ))
    (hM_eq : ∀ u q, S u q - A u q = opM_fn u q)
    (hP_eq : ∀ u q, S u q + A u q = opP_fn u q)
    (B : ℝ) (k : ℕ) (hk : k ≤ 3) :
    pairTaylorCoeff S A B k (fun p => Real.sin p.1) =
      (pairCoeffSt opM_st opP_st B k stSinX).eval := by
  have hopM : (fun u q => S u q - A u q) = opM_fn := by
    funext u q; exact hM_eq u q
  have hopP : (fun u q => S u q + A u q) = opP_fn := by
    funext u q; exact hP_eq u q
  have hP_0 : iterOp opP_fn 0 stSinX.eval = stSinX.eval := rfl
  have hP_1 : iterOp opP_fn 1 stSinX.eval = (opP_st stSinX).eval := hP stSinX degLe2_step0
  have hP_2 : iterOp opP_fn 2 stSinX.eval = (opP_st (opP_st stSinX)).eval := by
    change opP_fn (iterOp opP_fn 1 stSinX.eval) = _
    rw [hP_1]
    exact hP _ hP1
  have hP_3 : iterOp opP_fn 3 stSinX.eval = (opP_st (opP_st (opP_st stSinX))).eval := by
    change opP_fn (iterOp opP_fn 2 stSinX.eval) = _
    rw [hP_2]
    exact hP _ hP2
  have hM_1_0 : iterOp opM_fn 1 stSinX.eval = (opM_st stSinX).eval := hM stSinX degLe2_step0
  have hM_2_0 : iterOp opM_fn 2 stSinX.eval = (opM_st (opM_st stSinX)).eval := by
    change opM_fn (iterOp opM_fn 1 stSinX.eval) = _
    rw [hM_1_0]
    exact hM _ hM1
  have hM_3_0 : iterOp opM_fn 3 stSinX.eval = (opM_st (opM_st (opM_st stSinX))).eval := by
    change opM_fn (iterOp opM_fn 2 stSinX.eval) = _
    rw [hM_2_0]
    exact hM _ hM2
  have hM_1_P1 : iterOp opM_fn 1 (iterOp opP_fn 1 stSinX.eval) = (opM_st (opP_st stSinX)).eval := by
    rw [hP_1]
    exact hM _ hP1
  have hM_2_P1 : iterOp opM_fn 2 (iterOp opP_fn 1 stSinX.eval) =
      (opM_st (opM_st (opP_st stSinX))).eval := by
    change opM_fn (iterOp opM_fn 1 (iterOp opP_fn 1 stSinX.eval)) = _
    rw [hM_1_P1]
    exact hM _ hMP
  have hM_1_P2 : iterOp opM_fn 1 (iterOp opP_fn 2 stSinX.eval) =
      (opM_st (opP_st (opP_st stSinX))).eval := by
    rw [hP_2]
    exact hM _ hP2
  funext p
  rw [← stSinX_eval]
  simp only [pairTaylorCoeff, hopM, hopP]
  interval_cases k
  · simp [pairCoeffSt, TorusState.eval_smul, iterOp]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_one,
      pairCoeffSt, iterSt, TorusState.eval_smul, TorusState.eval_add]
    change (2 * B / ((1 : ℝ) + 1)) *
        ((((Nat.factorial 0 : ℝ) * (Nat.factorial 1 : ℝ))⁻¹ *
            iterOp opM_fn 0 (iterOp opP_fn 1 stSinX.eval) p +
          ((Nat.factorial 1 : ℝ) * (Nat.factorial 0 : ℝ))⁻¹ *
            iterOp opM_fn 1 (iterOp opP_fn 0 stSinX.eval) p)) = _
    rw [show iterOp opM_fn 0 (iterOp opP_fn 1 stSinX.eval) = iterOp opP_fn 1 stSinX.eval from rfl,
      hP_1, hP_0, hM_1_0]
    norm_num [Nat.factorial]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      pairCoeffSt, iterSt, TorusState.eval_smul, TorusState.eval_add]
    change (2 * B / ((2 : ℝ) + 1)) *
        (((((Nat.factorial 0 : ℝ) * (Nat.factorial 2 : ℝ))⁻¹ *
            iterOp opM_fn 0 (iterOp opP_fn 2 stSinX.eval) p +
          ((Nat.factorial 1 : ℝ) * (Nat.factorial 1 : ℝ))⁻¹ *
            iterOp opM_fn 1 (iterOp opP_fn 1 stSinX.eval) p) +
          ((Nat.factorial 2 : ℝ) * (Nat.factorial 0 : ℝ))⁻¹ *
            iterOp opM_fn 2 (iterOp opP_fn 0 stSinX.eval) p)) = _
    rw [show iterOp opM_fn 0 (iterOp opP_fn 2 stSinX.eval) = iterOp opP_fn 2 stSinX.eval from rfl,
      hP_2, hM_1_P1, hP_0, hM_2_0]
    norm_num [Nat.factorial]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      pairCoeffSt, iterSt, TorusState.eval_smul, TorusState.eval_add]
    change (2 * B / ((3 : ℝ) + 1)) *
        ((((((Nat.factorial 0 : ℝ) * (Nat.factorial 3 : ℝ))⁻¹ *
            iterOp opM_fn 0 (iterOp opP_fn 3 stSinX.eval) p +
          ((Nat.factorial 1 : ℝ) * (Nat.factorial 2 : ℝ))⁻¹ *
            iterOp opM_fn 1 (iterOp opP_fn 2 stSinX.eval) p) +
          ((Nat.factorial 2 : ℝ) * (Nat.factorial 1 : ℝ))⁻¹ *
            iterOp opM_fn 2 (iterOp opP_fn 1 stSinX.eval) p) +
          ((Nat.factorial 3 : ℝ) * (Nat.factorial 0 : ℝ))⁻¹ *
            iterOp opM_fn 3 (iterOp opP_fn 0 stSinX.eval) p)) = _
    rw [show iterOp opM_fn 0 (iterOp opP_fn 3 stSinX.eval) = iterOp opP_fn 3 stSinX.eval from rfl,
      hP_3, hM_1_P2, hM_2_P1, hP_0, hM_3_0]
    norm_num [Nat.factorial]

/-- **Example 5.1 (Exact Fourth-Order Coefficient `B D₀ γ / 48` on `𝕋²`):**
With `S = (D₀ / 2)(∂_x² + ∂_y²)`, `V = γ sin(y) ∂_x`, `W₁ = ∂_x`, `W₂ = ∂_y`, `f(x, y) = sin x`,
`g(x, y) = cos x cos y`, and normalized `𝕋²` inner product `torusInner`:
(1) `V + W₁` vs `V` gives `0` at orders `T, T², T³, T⁴` (`k = 0, 1, 2, 3`).
(2) `V + W₂` vs `V` gives `0` at orders `T, T², T³` (`k = 0, 1, 2`) and **EXACTLY `B * D₀ * γ / 48`**
at order `T⁴` (`k = 3`). -/
theorem ex_5_1_torus_fourth_order_coefficient_proved :
    ∀ (B D0 γ : ℝ),
      let S := laplaceOp D0
      let V := shearOp γ
      let V1 := fun f p => V f p + dxOp f p
      let V2 := fun f p => V f p + dyOp f p
      let f : ℝ × ℝ → ℝ := fun p => Real.sin p.1
      let g : ℝ × ℝ → ℝ := fun p => Real.cos p.1 * Real.cos p.2
      (∀ k ∈ ({0, 1, 2, 3} : Finset ℕ),
        torusInner g (fun p => pairTaylorCoeff S V1 B k f p - pairTaylorCoeff S V B k f p) = 0) ∧
      (∀ k ∈ ({0, 1, 2} : Finset ℕ),
        torusInner g (fun p => pairTaylorCoeff S V2 B k f p - pairTaylorCoeff S V B k f p) = 0) ∧
      torusInner g (fun p => pairTaylorCoeff S V2 B 3 f p - pairTaylorCoeff S V B 3 f p) =
        B * D0 * γ / 48 := by
  intro B D0 γ
  dsimp only
  let S := laplaceOp D0
  let V := shearOp γ
  let V1 : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) := fun f p => V f p + dxOp f p
  let V2 : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) := fun f p => V f p + dyOp f p
  let f : ℝ × ℝ → ℝ := fun p => Real.sin p.1
  let g : ℝ × ℝ → ℝ := fun p => Real.cos p.1 * Real.cos p.2
  have hV_eq : ∀ k ≤ 3,
      pairTaylorCoeff S V B k f = (pairCoeffSt (stMinusV D0 γ) (stPlusV D0 γ) B k stSinX).eval := by
    intro k hk
    refine eval_pairCoeffSt
      (fun u q => S u q - V u q) (fun u q => S u q + V u q)
      (stMinusV D0 γ) (stPlusV D0 γ)
      (stMinusV_eval D0 γ) (stPlusV_eval D0 γ)
      ?_ ?_ ?_ ?_ ?_ S V (fun _ _ => rfl) (fun _ _ => rfl) B k hk
    all_goals
      simp [TorusState.degLe2, YPoly.degLe2, stPlusV, stMinusV, TorusState.laplace,
        TorusState.shear, TorusState.add, TorusState.sub, stSinX, YPoly.zero,
        YPoly.add, YPoly.sub, YPoly.neg, YPoly.smul, YPoly.derivY, YPoly.mulSin]
  have hV1_eq : ∀ k ≤ 3,
      pairTaylorCoeff S V1 B k f =
        (pairCoeffSt (stMinusV1 D0 γ) (stPlusV1 D0 γ) B k stSinX).eval := by
    intro k hk
    refine eval_pairCoeffSt
      (fun u q => S u q - V1 u q) (fun u q => S u q + V1 u q)
      (stMinusV1 D0 γ) (stPlusV1 D0 γ)
      (stMinusV1_eval D0 γ) (stPlusV1_eval D0 γ)
      ?_ ?_ ?_ ?_ ?_ S V1 (fun _ _ => rfl) (fun _ _ => rfl) B k hk
    all_goals
      simp [TorusState.degLe2, YPoly.degLe2, stPlusV1, stMinusV1, TorusState.laplace,
        TorusState.shear, TorusState.dx, TorusState.add, TorusState.sub, stSinX, YPoly.zero,
        YPoly.add, YPoly.sub, YPoly.neg, YPoly.smul, YPoly.derivY, YPoly.mulSin]
  have hV2_eq : ∀ k ≤ 3,
      pairTaylorCoeff S V2 B k f =
        (pairCoeffSt (stMinusV2 D0 γ) (stPlusV2 D0 γ) B k stSinX).eval := by
    intro k hk
    refine eval_pairCoeffSt
      (fun u q => S u q - V2 u q) (fun u q => S u q + V2 u q)
      (stMinusV2 D0 γ) (stPlusV2 D0 γ)
      (stMinusV2_eval D0 γ) (stPlusV2_eval D0 γ)
      ?_ ?_ ?_ ?_ ?_ S V2 (fun _ _ => rfl) (fun _ _ => rfl) B k hk
    all_goals
      simp [TorusState.degLe2, YPoly.degLe2, stPlusV2, stMinusV2, TorusState.laplace,
        TorusState.shear, TorusState.dy, TorusState.add, TorusState.sub, stSinX, YPoly.zero,
        YPoly.add, YPoly.sub, YPoly.neg, YPoly.smul, YPoly.derivY, YPoly.mulSin]
  have hsub_inner : ∀ st₁ st₂ : TorusState,
      torusInner g (fun p => st₁.eval p - st₂.eval p) = (st₁.b.c1 - st₂.b.c1) / 4 := by
    intro st₁ st₂
    have heq : (fun p => st₁.eval p - st₂.eval p) = (st₁.sub st₂).eval := by
      funext p; exact (TorusState.eval_sub st₁ st₂ p).symm
    rw [heq, torusInner_g_evalState]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    have hkle : k ≤ 3 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      omega
    rw [hV1_eq k hkle, hV_eq k hkle, hsub_inner]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    all_goals
      simp only [pairCoeffSt, iterSt, stPlusV, stMinusV, stPlusV1, stMinusV1,
        TorusState.laplace, TorusState.shear, TorusState.dx, TorusState.add, TorusState.sub,
        TorusState.smul, stSinX, YPoly.zero, YPoly.add, YPoly.sub, YPoly.neg, YPoly.smul,
        YPoly.derivY, YPoly.mulSin]
      ring
  · intro k hk
    have hkle : k ≤ 3 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      omega
    rw [hV2_eq k hkle, hV_eq k hkle, hsub_inner]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    all_goals
      simp only [pairCoeffSt, iterSt, stPlusV, stMinusV, stPlusV2, stMinusV2,
        TorusState.laplace, TorusState.shear, TorusState.dy, TorusState.add, TorusState.sub,
        TorusState.smul, stSinX, YPoly.zero, YPoly.add, YPoly.sub, YPoly.neg, YPoly.smul,
        YPoly.derivY, YPoly.mulSin]
      ring
  · rw [hV2_eq 3 (by norm_num), hV_eq 3 (by norm_num), hsub_inner]
    simp only [pairCoeffSt, iterSt, stPlusV, stMinusV, stPlusV2, stMinusV2,
      TorusState.laplace, TorusState.shear, TorusState.dy, TorusState.add, TorusState.sub,
      TorusState.smul, stSinX, YPoly.zero, YPoly.add, YPoly.sub, YPoly.neg, YPoly.smul,
      YPoly.derivY, YPoly.mulSin]
    ring

end ClonalLineage

end
