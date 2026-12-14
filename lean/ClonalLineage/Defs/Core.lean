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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions for Spatial Branching Diffusions and Clonal Lineage Tracing

Shared pure-Mathlib definitions imported by both the frozen comparator challenge
(`comparator/Challenge.lean`) and the proof modules (`ClonalLineage/Proofs/`).
-/

@[expose] public section

noncomputable section

namespace ClonalLineage

open scoped BigOperators Matrix

/-- Bilinear diffusion quadratic form `∑_{i,j} u_i D_{ij} v_j`. -/
def quadForm {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, u i * D i j * v j

/-- Frobenius pairing `⟨D, H⟩ = ∑_{i,j} D_{ij} H_{ij}`. -/
def frobInner {d : ℕ} (D H : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, D i j * H i j

/-- Pointwise evaluation of the uniformly elliptic diffusion generator
`L f = b · df + (1/2) ⟨D, ∇² f⟩` (eq. 1). -/
def diffGen {d : ℕ} (b : Fin d → ℝ) (D : Matrix (Fin d) (Fin d) ℝ)
    (df : Fin d → ℝ) (hf : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (∑ i : Fin d, b i * df i) + (1 / 2 : ℝ) * frobInner D hf

/-- Capture-gauge transformed drift `b̃ = b - D d(log c)` (eq. 5). -/
def gaugeDrift {d : ℕ} (b : Fin d → ℝ) (D : Matrix (Fin d) (Fin d) ℝ)
    (dlogc : Fin d → ℝ) : Fin d → ℝ :=
  fun i => b i - ∑ j : Fin d, D i j * dlogc j

/-- Capture-gauge transformed net growth rate `r̃` in raw `c` form (Section 2, Proof Step 1). -/
def gaugeGrowth {d : ℕ} (r : ℝ) (b : Fin d → ℝ) (D : Matrix (Fin d) (Fin d) ℝ)
    (c ct : ℝ) (dc : Fin d → ℝ) (hc : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  r - (ct + diffGen b D dc hc) / c + quadForm D dc dc / (c ^ 2)

/-- Capture-gauge transformed net growth rate `r̃` in `log c` form (eq. 5). -/
def gaugeGrowthLog {d : ℕ} (r : ℝ) (b : Fin d → ℝ) (D : Matrix (Fin d) (Fin d) ℝ)
    (dtLogC : ℝ) (dlogc : Fin d → ℝ) (hlogc : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  r - (dtLogC + diffGen b D dlogc hlogc) + (1 / 2 : ℝ) * quadForm D dlogc dlogc

/-- Intrinsic curl two-form `(dα)_{ij} = ∂_i α_j - ∂_j α_i` from the Jacobian matrix `dAlpha`. -/
def curlTwoForm {d : ℕ} (dAlpha : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) : ℝ :=
  dAlpha i j - dAlpha j i

/-- Rooted binary marked tree topology with split times and leaf test functions (Section 2 & Theorem 3). -/
inductive BinaryTree (α : Type) : Type where
  | leaf (t : ℝ) (f : α) : BinaryTree α
  | split (s : ℝ) (left right : BinaryTree α) : BinaryTree α

/-- Recursive evaluation of a binary marked tree functional along an edge propagator family `P`. -/
def evalTree {X : Type} (P : ℝ → ℝ → (X → ℝ) → (X → ℝ)) (r : ℝ) :
    BinaryTree (X → ℝ) → (X → ℝ)
  | BinaryTree.leaf t f => P r t f
  | BinaryTree.split s l rt =>
      P r s (fun x => evalTree P s l x * evalTree P s rt x)

/-- Predicate stating that every leaf of a `BinaryTree` is observed at terminal horizon `T`. -/
def BinaryTree.allLeavesAt {α : Type} (T : ℝ) : BinaryTree α → Prop
  | BinaryTree.leaf t _ => t = T
  | BinaryTree.split _ l rt => l.allLeavesAt T ∧ rt.allLeavesAt T

/-- Iterated adjoint commutator `ad_V^j W` in any ring (`ad_V^0 W = W`,
`ad_V^{j+1} W = [V, ad_V^j W]`). -/
def adPow {R : Type*} [Ring R] (V : R) : ℕ → R → R
  | 0, W => W
  | n + 1, W => V * adPow V n W - adPow V n W * V

/-- Normalized Lebesgue `L²` inner product on the 2-torus `𝕋² = [0, 2π]²`. -/
def torusInner (g h : ℝ × ℝ → ℝ) : ℝ :=
  (4 * Real.pi ^ 2)⁻¹ *
    ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), g (x, y) * h (x, y)

/-- First partial derivative `∂_x` on `ℝ × ℝ → ℝ`. -/
def dxOp (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => deriv (fun x => f (x, p.2)) p.1

/-- First partial derivative `∂_y` on `ℝ × ℝ → ℝ`. -/
def dyOp (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => deriv (fun y => f (p.1, y)) p.2

/-- Isotropic diffusion operator `S = (D₀ / 2)(∂_x² + ∂_y²)` on `ℝ × ℝ`. -/
def laplaceOp (D0 : ℝ) (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => (D0 / 2) * (dxOp (dxOp f) p + dyOp (dyOp f) p)

/-- Shear transport vector field `V = γ sin(y) ∂_x` on `𝕋²` (Example 5.1). -/
def shearOp (γ : ℝ) (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => γ * Real.sin p.2 * dxOp f p

/-- Operator commutator `[X, Y] f = X(Y f) - Y(X f)`. -/
def commOp (X Y : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ)) (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => X (Y f) p - Y (X f) p

/-- Operator iteration `op^n f`. -/
def iterOp (op : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ)) : ℕ → (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ)
  | 0, f => f
  | n + 1, f => op (iterOp op n f)

/-- Exact coefficient of `T^{k+1}` in `Q_T(A) f = 2 B ∫_0^T e^{t(S-A)} e^{t(S+A)} f dt`
(Example 5.1). -/
def pairTaylorCoeff (S A : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ)) (B : ℝ) (k : ℕ)
    (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p =>
    (2 * B / ((k : ℝ) + 1)) *
      ∑ j ∈ Finset.range (k + 1),
        (((Nat.factorial j : ℝ) * (Nat.factorial (k - j) : ℝ))⁻¹) *
          iterOp (fun u q => S u q - A u q) j
            (iterOp (fun u q => S u q + A u q) (k - j) f) p

/-- Exact flat-torus within-clone pair operator eigenvalue `q_k` (Section 7.1). -/
def torusPairEig (B D0 T kSq : ℝ) : ℝ :=
  if kSq = 0 then 2 * B * T else 2 * B * (1 - Real.exp (-D0 * kSq * T)) / (D0 * kSq)

/-- Centered 1D Gaussian density `φ_v(x) = (2 π v)^{-1/2} exp(-x² / (2 v))`. -/
def gaussDensity (v x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x ^ 2) / (2 * v))

/-- Sibling-age-integrated Gaussian mixture density `p(y, x)` on `ℝ²` (Lemma 8.2). -/
def siblingMixDensity (w : ℝ → ℝ) (y x : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..1, w r * gaussDensity (1 - r / 2) y * gaussDensity (2 * r) x

/-- Contrast minimax rate exponent `p_rate = a / (2(a + 1))` (Theorem 7). -/
def minimaxContrastExp (a : ℝ) : ℝ :=
  a / (2 * (a + 1))

/-- Full-field Fourier–Galerkin root-`L²` rate exponent `a s / (2 s (a + 1) + a (d + 4))`
(Theorem 7(i)). -/
def fullFieldExp (a s d : ℝ) : ℝ :=
  (a * s) / (2 * s * (a + 1) + a * (d + 4))

end ClonalLineage

end
