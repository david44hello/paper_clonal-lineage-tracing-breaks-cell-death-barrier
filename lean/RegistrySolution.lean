-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import ClonalLineage

/-! # Capture-Gauge Conjugation, Dated-Pair Inversion, Agmon--Nirenberg Backward Uniqueness, Single-Snapshot Lyapunov & Torus Bracket Control, Positive-Kernel Limits, and `H⁻¹`-Coercivity Analysis for Clonal Lineage Tracing

Zero-custom-definition pure-Mathlib `v4.35.0` standalone target for the six
unconditional pure-Mathlib mathematical pillars backing Theorems 1--7,
Lemmas 4.1, 8.1--8.2, Corollary 6.1, Remark 2.1, Example 5.1, and Section 7.1
of *Clonal Lineage Tracing Breaks the Cell-Death Barrier in Single-Cell
Dynamics*: (1) exact second-order capture-gauge conjugation, exponential-tail
factorial-moment analytic continuation, and the Remark 2.1 Doob `q`-transform;
(2) dated-pair carré-du-champ bilinear defect, symmetric diffusion polarization,
weighted-Poisson energy uniqueness, and `ℝ^d` cutoff energy bound; (3) full
Agmon--Nirenberg Rayleigh-quotient backward uniqueness, explicit `d(d-1)/2`
skew-symmetric Killing basis, and nonlinear `S¹` diffeomorphism; (4) integrated
pair Lyapunov identity, Jacobi commutator chain modulo a two-sided ideal with
finite-dimensional termination, orthogonal semigroup conjugation, torus shear
commutators, and the exact fourth-order flat-torus bracket `B D₀ γ / 48`;
(5) strict positive-kernel integral, Poisson `h⁻ʲ` limit, balanced full-capture
log bound, non-compactness of continuous `L²` multiplication, `2π/Δt` aliasing
vs. irrational-ratio Kronecker density in `(0, ∞)`, and `Θ(Δ^a)` loop
perturbation; and (6) `H⁻¹`-coercivity averaging, exponential energy Grönwall,
flat-torus spectral equivalence, Mills-ratio and singular sibling-age Gaussian
integrals, exact `d ≥ 3` terminal-edge log integral, and periodic `S¹`
integration by parts.

Global infinite-dimensional parabolic PDE regularity and branching-SDE
weak-convergence constructions remain outside this pure-Mathlib comparison.
-/

@[expose] public section

noncomputable section

namespace ClonalLineageTarget

open scoped BigOperators Matrix

private lemma adPow_eq_natRec {R : Type} [Ring R] (V : R) (n : ℕ) (W : R) :
    ClonalLineage.adPow V n W = Nat.rec W (fun _ ih => V * ih - ih * V) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change V * ClonalLineage.adPow V k W - ClonalLineage.adPow V k W * V = _
    rw [ih]

private lemma iterOp_eq_natRec (op : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ)) (n : ℕ) (f : ℝ × ℝ → ℝ) :
    ClonalLineage.iterOp op n f = Nat.rec f (fun _ ih => op ih) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change op (ClonalLineage.iterOp op k f) = _
    rw [ih]

/-- Unified zero-custom-definition theorem establishing all six unconditional
pure-Mathlib mathematical pillars of *Clonal Lineage Tracing Breaks the
Cell-Death Barrier in Single-Cell Dynamics*. -/
theorem clonal_lineage_core_engines :
    -- Pure-Mathlib local shorthands (zero custom declarations in environment)
    let quadForm : {d : ℕ} → Matrix (Fin d) (Fin d) ℝ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ :=
      fun {d} D u v => ∑ i : Fin d, ∑ j : Fin d, u i * D i j * v j
    let diffGen : {d : ℕ} → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ →
        (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ → ℝ :=
      fun {d} b D df hf =>
        (∑ i : Fin d, b i * df i) + (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, D i j * hf i j
    let gaugeDrift : {d : ℕ} → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ →
        (Fin d → ℝ) → (Fin d → ℝ) :=
      fun {d} b D dlogc i => b i - ∑ j : Fin d, D i j * dlogc j
    let gaugeGrowth : {d : ℕ} → ℝ → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ →
        ℝ → ℝ → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ → ℝ :=
      fun {d} r b D c ct dc hc =>
        r - (ct + diffGen b D dc hc) / c + quadForm D dc dc / (c ^ 2)
    let gaugeGrowthLog : {d : ℕ} → ℝ → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ →
        ℝ → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ → ℝ :=
      fun {d} r b D dtLogC dlogc hlogc =>
        r - (dtLogC + diffGen b D dlogc hlogc) + (1 / 2 : ℝ) * quadForm D dlogc dlogc
    let adPow : {R : Type} → [Ring R] → R → ℕ → R → R :=
      fun {R} [_] V n W => Nat.rec W (fun _ ih => V * ih - ih * V) n
    let dxOp : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) :=
      fun f p => deriv (fun x => f (x, p.2)) p.1
    let dyOp : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) :=
      fun f p => deriv (fun y => f (p.1, y)) p.2
    let laplaceOp : ℝ → (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) :=
      fun D0 f p => (D0 / 2) * (dxOp (dxOp f) p + dyOp (dyOp f) p)
    let shearOp : ℝ → (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) :=
      fun γ f p => γ * Real.sin p.2 * dxOp f p
    let commOp : ((ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ)) → ((ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ)) →
        (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) :=
      fun X Y f p => X (Y f) p - Y (X f) p
    let iterOp : ((ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ)) → ℕ → (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) :=
      fun op n f => Nat.rec f (fun _ ih => op ih) n
    let pairTaylorCoeff : ((ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ)) → ((ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ)) →
        ℝ → ℕ → (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) :=
      fun S A B k f p =>
        (2 * B / ((k : ℝ) + 1)) *
          ∑ j ∈ Finset.range (k + 1),
            (((Nat.factorial j : ℝ) * (Nat.factorial (k - j) : ℝ))⁻¹) *
              iterOp (fun u q => S u q - A u q) j
                (iterOp (fun u q => S u q + A u q) (k - j) f) p
    let torusInner : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) → ℝ :=
      fun g h =>
        (4 * Real.pi ^ 2)⁻¹ *
          ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), g (x, y) * h (x, y)
    let torusPairEig : ℝ → ℝ → ℝ → ℝ → ℝ :=
      fun B D0 T kSq =>
        if kSq = 0 then 2 * B * T else 2 * B * (1 - Real.exp (-D0 * kSq * T)) / (D0 * kSq)
    -- Pillar 1: Capture-Efficiency Gauge Conjugation, Factorial Analytic Continuation & Doob q-Transform (Thm 1, Rem 2.1)
    ((∀ {d : ℕ} (r : ℝ) (b : Fin d → ℝ) (D : Matrix (Fin d) (Fin d) ℝ),
        Dᵀ = D →
        ∀ (c ct f ft : ℝ) (dc df : Fin d → ℝ) (hc hf : Matrix (Fin d) (Fin d) ℝ),
          c ≠ 0 →
          let dlogc : Fin d → ℝ := fun i => dc i / c
          let hlogc : Matrix (Fin d) (Fin d) ℝ :=
            fun i j => hc i j / c - dc i * dc j / c ^ 2
          let dcf : Fin d → ℝ := fun i => c * df i + f * dc i
          let hcf : Matrix (Fin d) (Fin d) ℝ :=
            fun i j => c * hf i j + dc i * df j + df i * dc j + f * hc i j
          gaugeGrowth r b D c ct dc hc =
              gaugeGrowthLog r b D (ct / c) dlogc hlogc ∧
            c⁻¹ * (ft * c + f * ct + diffGen (gaugeDrift b D dlogc) D dcf hcf +
                gaugeGrowth r b D c ct dc hc * (c * f)) =
              ft + diffGen b D df hf + r * f) ∧
      (∀ (a a_tilde : ℕ → ℝ) (lam : ℝ),
        Summable (fun n => |a n| * (3 : ℝ) ^ n) →
        Summable (fun n => |a_tilde n| * (3 : ℝ) ^ n) →
        (∀ m : ℕ,
          (∑' n : ℕ, (Nat.descFactorial n m : ℝ) * a_tilde n) =
            lam * ∑' n : ℕ, (Nat.descFactorial n m : ℝ) * a n) →
        (∀ k : ℕ, a_tilde k = lam * a k) ∧
        (lam ≠ 0 → (∑' k : ℕ, a (k + 1)) ≠ 0 →
          ∀ k : ℕ, a_tilde (k + 1) / (∑' j : ℕ, a_tilde (j + 1)) =
            a (k + 1) / (∑' j : ℕ, a (j + 1)))) ∧
      (∀ {d : ℕ} (r β q qt : ℝ) (b : Fin d → ℝ) (D : Matrix (Fin d) (Fin d) ℝ)
        (dq : Fin d → ℝ) (hq : Matrix (Fin d) (Fin d) ℝ),
        Dᵀ = D → q ≠ 0 →
        -qt = diffGen b D dq hq + r * q - β * q ^ 2 →
        let c := q⁻¹
        let ct := -qt / q ^ 2
        let dc : Fin d → ℝ := fun i => -dq i / q ^ 2
        let hc : Matrix (Fin d) (Fin d) ℝ :=
          fun i j => -hq i j / q ^ 2 + 2 * dq i * dq j / q ^ 3
        let dlogc : Fin d → ℝ := fun i => dc i / c
        let dlogq : Fin d → ℝ := fun i => dq i / q
        gaugeDrift b D dlogc = (fun i => b i + ∑ j, D i j * dlogq j) ∧
        gaugeGrowth r b D c ct dc hc = β * q ∧
        β / c - gaugeGrowth r b D c ct dc hc = 0)) ∧
    -- Pillar 2: Dated-Pair Carre-du-Champ Inversion & Weighted-Poisson Energy Uniqueness (Thm 2, Sec 7.1)
    ((∀ {d : ℕ} (v : Fin d → ℝ) (D : Matrix (Fin d) (Fin d) ℝ) (k : ℝ),
        Dᵀ = D →
        (∀ (f g : ℝ) (df dg : Fin d → ℝ) (hf hg : Matrix (Fin d) (Fin d) ℝ),
          let dfg : Fin d → ℝ := fun i => f * dg i + g * df i
          let hfg : Matrix (Fin d) (Fin d) ℝ :=
            fun i j => f * hg i j + g * hf i j + df i * dg j + dg i * df j
          (diffGen v D df hf + k * f) * g + f * (diffGen v D dg hg + k * g) -
            (diffGen v D dfg hfg + k * (f * g)) =
            k * f * g - quadForm D df dg) ∧
        (∀ (D1 D2 : Matrix (Fin d) (Fin d) ℝ),
          D1ᵀ = D1 → D2ᵀ = D2 →
          (∀ u w : Fin d → ℝ, quadForm D1 u w = quadForm D2 u w) → D1 = D2)) ∧
      (∀ {ι : Type} [Fintype ι] {d : ℕ}
        (m : ι → ℝ) (D : ι → Matrix (Fin d) (Fin d) ℝ) (dΦ : ι → Fin d → ℝ),
        (∀ x, 0 < m x) →
        (∀ x (u : Fin d → ℝ), u ≠ 0 → 0 < quadForm (D x) u u) →
        (∑ x : ι, m x * quadForm (D x) (dΦ x) (dΦ x)) = 0 →
        ∀ x, dΦ x = 0) ∧
      (∀ (E_K E_tot C M K : ℝ),
        0 ≤ E_K → 0 ≤ E_tot → 0 ≤ C → 0 ≤ M → 0 ≤ K →
        (∀ R : ℝ, 0 < R →
          E_K ≤ 2 * K * Real.sqrt E_tot * Real.sqrt (C ^ 2 * M / R ^ 2)) →
        E_K = 0)) ∧
    -- Pillar 3: Agmon-Nirenberg Backward Uniqueness, Skew-Symmetric Killing Basis & Nonlinear S^1 Diffeomorphism (Lem 4.1, Thm 3)
    ((∀ {n : ℕ} {a t C : ℝ}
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
        y t = 0 → y a = 0) ∧
      (∀ d : ℕ,
        ∃ B : Fin (d * (d - 1) / 2) → Matrix (Fin d) (Fin d) ℝ,
          LinearIndependent ℝ B ∧
          (∀ idx, (B idx)ᵀ = -(B idx)) ∧
          (∀ M : Matrix (Fin d) (Fin d) ℝ, Mᵀ = -M →
            M ∈ Submodule.span ℝ (Set.range B))) ∧
      (let ψ : ℝ → ℝ := fun x => x + (7 / 20 : ℝ) * Real.sin x;
        (∀ x, HasDerivAt ψ (1 + (7 / 20 : ℝ) * Real.cos x) x ∧
          (13 / 20 : ℝ) ≤ 1 + (7 / 20 : ℝ) * Real.cos x ∧
          1 + (7 / 20 : ℝ) * Real.cos x ≤ 27 / 20) ∧
        StrictMono ψ ∧ Function.Bijective ψ)) ∧
    -- Pillar 4: Integrated Pair Lyapunov Identity, Jacobi Commutator Chain, Semigroup Conjugation & Exact B D0 gamma / 48 Torus Bracket (Thm 4, Ex 5.1)
    ((∀ {n : ℕ} (S V : Matrix (Fin n) (Fin n) ℝ)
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
          Q.mulVec (fun _ => 1) = (fun _ => 2 * B * T))) ∧
      ((∀ {R : Type} [Ring R] (I : TwoSidedIdeal R) (S Q V R_rhs X : R),
          S * Q + Q * S + (Q * V - V * Q) = R_rhs →
          S * X = X * S →
          Q * X - X * Q ∈ I →
          R_rhs * X - X * R_rhs ∈ I →
          Q * (V * X - X * V) - (V * X - X * V) * Q ∈ I) ∧
        (∀ {R : Type} [Ring R] [Algebra ℝ R] (K : Submodule ℝ R) (L : ℕ)
          [FiniteDimensional ℝ K] (V W : R),
          Module.finrank ℝ K ≤ L →
          (∀ j : ℕ, j ≤ L → adPow V j W ∈ K) →
          ∀ j : ℕ, adPow V j W ∈
            Submodule.span ℝ (Set.range (fun m : Fin L => adPow V m.1 W)))) ∧
      (∀ {n : ℕ} (A W : Matrix (Fin n) (Fin n) ℝ)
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
            (-(((A + W) * (U (T - a) * E (b - a) * (U (T - b))ᵀ)) i j)) a)) ∧
      (∀ (γ : ℝ),
        (∀ (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ),
          DifferentiableAt ℝ (fun x => dxOp f (x, p.2)) p.1 →
          commOp (shearOp γ) dxOp f p = 0) ∧
        (∀ (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ),
          HasDerivAt (fun y => dxOp f (p.1, y)) (dyOp (dxOp f) p) p.2 →
          dxOp (dyOp f) p = dyOp (dxOp f) p →
          commOp (shearOp γ) dyOp f p = -(γ * Real.cos p.2) * dxOp f p)) ∧
      (∀ (B D0 γ : ℝ),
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
          B * D0 * γ / 48)) ∧
    -- Pillar 5: Positive-Kernel Limits, Non-Compact L^2 Multiplication, Aliasing vs. Kronecker Density & Loop Perturbation (Thms 5-6, Cor 6.1)
    (((∀ (t : ℝ) (w h : ℝ → ℝ),
          0 < t → ContinuousOn w (Set.Icc 0 t) → ContinuousOn h (Set.Icc 0 t) →
          (∀ s ∈ Set.Icc 0 t, 0 < w s) → h t ≠ 0 →
          0 < 2 * ∫ s in (0 : ℝ)..t, w s * (h s) ^ 2) ∧
        (∀ (a : ℝ) (j : ℕ) (I : ℝ → ℝ),
          Filter.Tendsto (fun h => I h / h) (nhdsWithin 0 (Set.Ioi 0)) (nhds a) →
          Filter.Tendsto (fun h => h⁻¹ ^ j * (I h ^ j / (Nat.factorial j : ℝ) * Real.exp (-I h)))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (a ^ j / (Nat.factorial j : ℝ)))) ∧
        (∀ (β h : ℝ), 0 ≤ β → 0 ≤ h → β * h ≤ 1 / 2 →
          |2 * β * h - 2 * Real.log (1 + β * h) - β ^ 2 * h ^ 2| ≤ 2 * (β * h) ^ 3)) ∧
      (∀ (φ : ℝ → ℝ) (x₀ : ℝ),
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
                (∫ x in (a n)..(b n), (φ x * ψ n x) ^ 2))) ∧
      ((∀ (x b Δt : ℝ) (m k : ℤ), Δt ≠ 0 →
          Complex.exp (Complex.I * (m : ℂ) * ((x + (b + 2 * Real.pi * (k : ℝ) / Δt) * Δt : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (m : ℂ) * ((x + b * Δt : ℝ) : ℂ))) ∧
        (∀ (Δt₁ Δt₂ : ℝ) (k : ℤ),
          Δt₁ ≠ 0 → Irrational (Δt₂ / Δt₁) → k ≠ 0 →
          Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) * (Δt₂ / Δt₁) : ℝ) : ℂ)) ≠ 1) ∧
        (∀ (Δt₁ Δt₂ : ℝ),
          0 < Δt₁ → 0 < Δt₂ → Irrational (Δt₁ / Δt₂) →
          ∀ (τ ε : ℝ), 0 < τ → 0 < ε →
            ∃ n₁ n₂ : ℤ, 0 < (n₁ : ℝ) * Δt₁ + (n₂ : ℝ) * Δt₂ ∧
              |(n₁ : ℝ) * Δt₁ + (n₂ : ℝ) * Δt₂ - τ| < ε)) ∧
      (∀ (x η Δ a t_i : ℝ) (χ χ' : ℝ → ℝ),
        0 < Δ → χ 0 = 0 → χ 1 = 0 →
        (∀ u, HasDerivAt χ (χ' u) u) →
        let Φ : ℝ → ℝ := fun t => x + η * Δ ^ (a + 1) * χ ((t - t_i) / Δ)
        Φ t_i = x ∧ Φ (t_i + Δ) = x ∧
        ∀ t, HasDerivAt Φ (η * Δ ^ a * χ' ((t - t_i) / Δ)) t)) ∧
    -- Pillar 6: H^{-1}-Coercivity, Mills-Ratio & Singular Sibling-Age Integrals, Terminal-Edge Log Integral & Periodic S^1 IBP (Lems 8.1-8.2, Thm 7)
    (((∀ (t C : ℝ) (y y' E : ℝ → ℝ),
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
              torusPairEig B D0 T kSq ≤ lam1 * (1 + kSq)⁻¹)) ∧
      ((∀ a : ℝ, 0 ≤ a →
          ∫ u in Set.Ioi a, Real.exp (-(u ^ 2)) ≤
            (Real.sqrt Real.pi / 2) * Real.exp (-(a ^ 2))) ∧
        (∀ x : ℝ,
          |x| * ∫ r in Set.Ioc (0 : ℝ) 1,
              r ^ (-(3 / 2 : ℝ)) * Real.exp (-(x ^ 2) / (4 * r)) ≤
            2 * Real.sqrt Real.pi * Real.exp (-(x ^ 2) / 4))) ∧
      ((∀ (z t κ : ℝ), 0 < z → z ^ 2 ≤ t →
          min 1 (z ^ 2 / t) + 2 * κ * ∫ r in (0 : ℝ)..t, min 1 (z ^ 2 / r) =
            z ^ 2 / t + 2 * κ * z ^ 2 * (1 + Real.log (t / z ^ 2))) ∧
        (∀ (g g' g'' : ℝ → ℝ),
          g (2 * Real.pi) = g 0 → g' (2 * Real.pi) = g' 0 →
          (∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), HasDerivAt g (g' x) x) →
          (∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), HasDerivAt g' (g'' x) x) →
          ContinuousOn g' (Set.Icc 0 (2 * Real.pi)) →
          ContinuousOn g'' (Set.Icc 0 (2 * Real.pi)) →
          ∫ x in (0 : ℝ)..(2 * Real.pi), g x * g'' x =
            -(∫ x in (0 : ℝ)..(2 * Real.pi), (g' x) ^ 2)))) := by
  refine ⟨⟨ClonalLineage.thm_1_gauge_conjugation_and_invariants_proved.1,
      ClonalLineage.thm_1_factorial_analytic_continuation_and_doob_q_proved.1, ?_⟩,
    ⟨ClonalLineage.thm_2_dated_pair_inversion_and_empty_clone_cancel_proved.1,
      ClonalLineage.thm_2_weighted_poisson_uniqueness_and_cutoff_proved.{0}.1,
      ClonalLineage.thm_2_weighted_poisson_uniqueness_and_cutoff_proved.{0}.2⟩,
    ⟨ClonalLineage.lem_4_1_agmon_nirenberg_backward_uniqueness_proved.2,
      fun d => (ClonalLineage.thm_3_instantaneous_killing_necessity_and_dim_proved.2 d).1,
      ClonalLineage.thm_3_global_pullback_and_tree_sufficiency_proved.{0}.2.2⟩,
    ⟨@ClonalLineage.thm_4_integrated_lyapunov_identity_proved,
      ⟨ClonalLineage.thm_4_jacobi_commutator_chain_and_termination_proved.{0, 0}.1, ?_⟩,
      @ClonalLineage.thm_4_semigroup_conjugation_sufficiency_proved,
      fun γ => ⟨(ClonalLineage.ex_5_1_torus_shear_commutators_proved γ).1,
        (ClonalLineage.ex_5_1_torus_shear_commutators_proved γ).2.1⟩,
      ?_⟩,
    ⟨⟨ClonalLineage.thm_5_positive_kernel_and_gauge_breakers_proved.1,
        ClonalLineage.thm_5_positive_kernel_and_gauge_breakers_proved.2.2.2.2.1,
        ClonalLineage.thm_5_positive_kernel_and_gauge_breakers_proved.2.2.2.2.2⟩,
      @ClonalLineage.cor_6_1_noncompact_multiplication_and_three_time_B_proved,
      ClonalLineage.thm_6_single_lag_aliasing_and_incommensurate_breaking_proved,
      ClonalLineage.thm_6_time_grid_and_girsanov_rates_proved.1⟩,
    ⟨ClonalLineage.lem_8_1_h_minus_1_coercivity_and_energy_core_proved,
      ⟨ClonalLineage.lem_8_2_sibling_mixture_and_yule_tail_core_proved.2.1,
        ClonalLineage.lem_8_2_sibling_mixture_and_yule_tail_core_proved.2.2.1⟩,
      ⟨ClonalLineage.thm_7_minimax_lower_bound_calibration_proved.2.1,
        ClonalLineage.thm_7_minimax_lower_bound_calibration_proved.2.2.2⟩⟩⟩
  · intro d r β q qt b D dq hq hsym hq0 hfkpp
    exact (ClonalLineage.thm_1_factorial_analytic_continuation_and_doob_q_proved.2
      r β q qt b D dq hq hsym hq0 hfkpp).2
  · intro R _ _ K L _ V W hdim hK j
    have h := ClonalLineage.thm_4_jacobi_commutator_chain_and_termination_proved.{0, 0}.2
      K L V W hdim (fun m hm => by simpa only [adPow_eq_natRec] using hK m hm) j
    simpa only [adPow_eq_natRec] using h
  · intro B D0 γ
    have h := ClonalLineage.ex_5_1_torus_fourth_order_coefficient_proved B D0 γ
    have hpair : ∀ (S A : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ)) (k : ℕ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ),
        ClonalLineage.pairTaylorCoeff S A B k f p =
          (2 * B / ((k : ℝ) + 1)) *
            ∑ j ∈ Finset.range (k + 1),
              (((Nat.factorial j : ℝ) * (Nat.factorial (k - j) : ℝ))⁻¹) *
                Nat.rec (Nat.rec f (fun _ ih => fun q => S ih q + A ih q) (k - j))
                  (fun _ ih => fun q => S ih q - A ih q) j p := by
      intro S A k f p
      unfold ClonalLineage.pairTaylorCoeff
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      rw [iterOp_eq_natRec, iterOp_eq_natRec]
    simp only [hpair] at h
    exact h

end ClonalLineageTarget

end
