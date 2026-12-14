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
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Capture-Efficiency Gauge Equivalence, Dated-Pair Inversion, & Positive-Kernel Gauge Breakers

Unconditional pure-Mathlib proofs of Theorems 1, 2, 5, Remark 2.1, and the `ℝ^d`
weighted-Poisson cutoff uniqueness of Section 7.1.
-/

public section

noncomputable section

namespace ClonalLineage

open scoped BigOperators Matrix

private lemma quadForm_symm {d : ℕ} {D : Matrix (Fin d) (Fin d) ℝ} (hD : Dᵀ = D)
    (u v : Fin d → ℝ) :
    quadForm D u v = quadForm D v u := by
  unfold quadForm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : D j i = D i j := congrFun (congrFun hD i) j
  rw [hij]
  ring

/-- **Theorem 1(i),(iii) (Exact Space-Time Capture-Gauge Conjugation, Invariants, and Uniform-Capture Immunity, eqs. 2, 5).** -/
theorem thm_1_gauge_conjugation_and_invariants_proved :
    (∀ {d : ℕ} (r : ℝ) (b : Fin d → ℝ) (D : Matrix (Fin d) (Fin d) ℝ),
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
    (∀ (β ρ u c s_c t_c K lam : ℝ),
      β ≠ 0 → ρ ≠ 0 → c ≠ 0 → s_c ≠ 0 → t_c ≠ 0 →
      let β_t := β / c
      let ρ_t := c * ρ
      let u_t := lam * u / c
      let K_t := s_c * K * t_c⁻¹
      β_t * ρ_t = β * ρ ∧
      u_t / β_t = lam * (u / β) ∧
      (s_c * ρ)⁻¹ * K_t * (t_c * ρ) = ρ⁻¹ * K * ρ ∧
      (β / s_c) * K_t * (β / t_c)⁻¹ = β * K * β⁻¹) ∧
    ((1 : ℝ) / (1 / 2) = 2 ∧ (1 / 2 : ℝ) * (1 / 2) = 1 / 4 ∧
      (2 : ℝ) * (1 / 4) = 1 * (1 / 2)) ∧
    (∀ {d : ℕ} (dAlpha H : Matrix (Fin d) (Fin d) ℝ),
      Hᵀ = H →
      ∀ i j : Fin d, curlTwoForm (dAlpha - H) i j = curlTwoForm dAlpha i j) ∧
    (∀ {d : ℕ} (r : ℝ) (b : Fin d → ℝ) (D : Matrix (Fin d) (Fin d) ℝ)
      (c ct : ℝ), c ≠ 0 →
      gaugeDrift b D (fun _ => 0) = b ∧
      gaugeGrowth r b D c ct (fun _ => 0) (fun _ _ => 0) - r = -(ct / c)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d r b D hD c ct f ft dc df hc hf hc0
    dsimp only
    have hD_sym : ∀ i j, D j i = D i j := fun i j => congrFun (congrFun hD i) j
    have hsum_bd : ∑ i : Fin d, b i * (dc i / c) = (∑ i : Fin d, b i * dc i) / c := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hsum_quad :
        quadForm D (fun i => dc i / c) (fun i => dc i / c) =
          quadForm D dc dc / c ^ 2 := by
      unfold quadForm
      simp_rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have hsum_frob :
        frobInner D (fun i j => hc i j / c - dc i * dc j / c ^ 2) =
          frobInner D hc / c - quadForm D dc dc / c ^ 2 := by
      unfold frobInner quadForm
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_div]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    have hgrowth :
        gaugeGrowth r b D c ct dc hc =
          gaugeGrowthLog r b D (ct / c) (fun i => dc i / c)
            (fun i j => hc i j / c - dc i * dc j / c ^ 2) := by
      unfold gaugeGrowth gaugeGrowthLog diffGen
      rw [hsum_bd, hsum_frob, hsum_quad]
      ring
    refine ⟨hgrowth, ?_⟩
    -- Expand the conjugated operator
    have hdrift_expand :
        ∑ i : Fin d, (b i - ∑ j : Fin d, D i j * (dc j / c)) * (c * df i + f * dc i) =
          c * (∑ i : Fin d, b i * df i) + f * (∑ i : Fin d, b i * dc i) -
            quadForm D df dc - (f / c) * quadForm D dc dc := by
      have h1 :
          ∑ i : Fin d, (b i - ∑ j : Fin d, D i j * (dc j / c)) * (c * df i + f * dc i) =
            (∑ i : Fin d, (c * (b i * df i) + f * (b i * dc i))) -
              ((∑ i : Fin d, ∑ j : Fin d, df i * D i j * dc j) +
                (f / c) * ∑ i : Fin d, ∑ j : Fin d, dc i * D i j * dc j) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sub_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        have hinner :
            ∑ j : Fin d, D i j * (dc j / c) * (c * df i + f * dc i) =
              ∑ j : Fin d, (df i * D i j * dc j + f / c * (dc i * D i j * dc j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          field_simp [hc0]
        rw [hinner]
        ring
      rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      unfold quadForm
      ring
    have hfrob_expand :
        frobInner D (fun i j => c * hf i j + dc i * df j + df i * dc j + f * hc i j) =
          c * frobInner D hf + quadForm D dc df + quadForm D df dc + f * frobInner D hc := by
      unfold frobInner quadForm
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hA : ∑ i : Fin d, ∑ j : Fin d, D i j * (c * hf i j) =
          c * ∑ i : Fin d, ∑ j : Fin d, D i j * hf i j := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      have hB : ∑ i : Fin d, ∑ j : Fin d, D i j * (dc i * df j) =
          ∑ i : Fin d, ∑ j : Fin d, dc i * D i j * df j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      have hC : ∑ i : Fin d, ∑ j : Fin d, D i j * (df i * dc j) =
          ∑ i : Fin d, ∑ j : Fin d, df i * D i j * dc j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      have hD' : ∑ i : Fin d, ∑ j : Fin d, D i j * (f * hc i j) =
          f * ∑ i : Fin d, ∑ j : Fin d, D i j * hc i j := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hA, hB, hC, hD']
    have hsym_cross : quadForm D dc df = quadForm D df dc := quadForm_symm hD dc df
    unfold gaugeDrift gaugeGrowth
    unfold diffGen
    dsimp only
    rw [hdrift_expand, hfrob_expand, hsym_cross]
    field_simp [hc0]
    ring
  · intro β ρ u c s_c t_c K lam hβ hρ hc hsc htc
    refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hβ, hρ, hc, hsc, htc]
  · norm_num
  · intro d dAlpha H hH i j
    unfold curlTwoForm
    have hij : H j i = H i j := congrFun (congrFun hH i) j
    simp only [Matrix.sub_apply]
    linarith
  · intro d r b D c ct hc0
    refine ⟨?_, ?_⟩
    · funext i
      simp [gaugeDrift]
    · simp [gaugeGrowth, diffGen, frobInner, quadForm]

private lemma descFactorial_eq_choose_mul (n k m : ℕ) :
    Nat.descFactorial n (k + m) =
      Nat.factorial k * Nat.factorial m * Nat.choose n k * Nat.choose (n - k) m := by
  by_cases h : k + m ≤ n
  · have hk : k ≤ n := Nat.le_of_add_right_le h
    have hm : m ≤ n - k := Nat.le_sub_of_add_le' h
    have h1 := Nat.descFactorial_eq_factorial_mul_choose n (k + m)
    have h2 : Nat.choose n (k + m) * Nat.choose (k + m) k =
        Nat.choose n k * Nat.choose (n - k) m := by
      have h3 := Nat.choose_mul (n := n) (Nat.le_add_right k m)
      simpa [Nat.add_sub_cancel_left] using h3
    have h5 : Nat.factorial (k + m) =
        Nat.factorial k * Nat.factorial m * Nat.choose (k + m) k := by
      have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k m)
      rw [Nat.add_sub_cancel_left] at this
      linarith
    rw [h1, h5]
    calc
      Nat.factorial k * Nat.factorial m * Nat.choose (k + m) k * Nat.choose n (k + m)
          = Nat.factorial k * Nat.factorial m * (Nat.choose n (k + m) * Nat.choose (k + m) k) := by
            ring
      _ = Nat.factorial k * Nat.factorial m * (Nat.choose n k * Nat.choose (n - k) m) := by
            rw [h2]
      _ = Nat.factorial k * Nat.factorial m * Nat.choose n k * Nat.choose (n - k) m := by
            ring
  · have hlt : n < k + m := Nat.lt_of_not_ge h
    rw [Nat.descFactorial_eq_zero_iff_lt.2 hlt]
    by_cases hk : n < k
    · rw [Nat.choose_eq_zero_of_lt hk]
      simp
    · have hm : n - k < m := by omega
      rw [Nat.choose_eq_zero_of_lt hm]
      simp

private lemma choose_mul_two_pow_le_three_pow (n k : ℕ) :
    (Nat.choose n k : ℝ) * (2 : ℝ) ^ (n - k) ≤ (3 : ℝ) ^ n := by
  by_cases hk : k ≤ n
  · have hsum : ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * (2 : ℝ) ^ (n - j) =
        (3 : ℝ) ^ n := by
      have hb := add_pow (1 : ℝ) (2 : ℝ) n
      have h3 : (1 : ℝ) + 2 = 3 := by norm_num
      rw [h3] at hb
      rw [hb]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [← hsum]
    exact Finset.single_le_sum (f := fun j => (Nat.choose n j : ℝ) * (2 : ℝ) ^ (n - j))
      (fun j _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]
    simp only [Nat.cast_zero, zero_mul]
    positivity

/-- **Theorem 1(i),(ii) (Factorial-Moment Analytic Continuation) & Remark 2.1 (Doob `q`-Transform).** -/
theorem thm_1_factorial_analytic_continuation_and_doob_q_proved :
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
      β / c = β * q ∧
      gaugeDrift b D dlogc = (fun i => b i + ∑ j, D i j * dlogq j) ∧
      gaugeGrowth r b D c ct dc hc = β * q ∧
      β / c - gaugeGrowth r b D c ct dc hc = 0) := by
  refine ⟨?_, ?_⟩
  · intro a a_tilde lam ha ha_tilde hmom
    let diff : ℕ → ℝ := fun n => a_tilde n - lam * a n
    have hdiff_sum3 : Summable (fun n => |diff n| * (3 : ℝ) ^ n) := by
      have hdom : Summable (fun n => |a_tilde n| * (3 : ℝ) ^ n + |lam| * (|a n| * (3 : ℝ) ^ n)) :=
        ha_tilde.add (ha.mul_left |lam|)
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hdom
      have htri : |diff n| ≤ |a_tilde n| + |lam| * |a n| := by
        simpa [diff, abs_mul] using abs_sub (a_tilde n) (lam * a n)
      have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ n := by positivity
      calc
        |diff n| * (3 : ℝ) ^ n ≤ (|a_tilde n| + |lam| * |a n|) * (3 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right htri h3
        _ = |a_tilde n| * (3 : ℝ) ^ n + |lam| * (|a n| * (3 : ℝ) ^ n) := by ring
    have hdiff_eq : ∀ k : ℕ, diff k = 0 := by
      intro k
      let g : ℕ × ℕ → ℝ := fun p =>
        (-1 : ℝ) ^ p.1 * ((Nat.choose p.2 k : ℝ) * (Nat.choose (p.2 - k) p.1 : ℝ)) * diff p.2
      have hrow_abs : ∀ n : ℕ,
          ∑' m : ℕ, |g (m, n)| = |diff n| * (Nat.choose n k : ℝ) * (2 : ℝ) ^ (n - k) := by
        intro n
        have hfin : ∑' m : ℕ, |g (m, n)| =
            ∑ m ∈ Finset.range (n - k + 1), |g (m, n)| := by
          refine tsum_eq_sum fun m hm => ?_
          have hgt : n - k < m := Nat.lt_of_not_ge (fun hle => hm (Finset.mem_range.2 (Nat.lt_succ_of_le hle)))
          simp [g, Nat.choose_eq_zero_of_lt hgt]
        rw [hfin]
        have hsimp : ∑ m ∈ Finset.range (n - k + 1), |g (m, n)| =
            |diff n| * (Nat.choose n k : ℝ) *
              ∑ m ∈ Finset.range (n - k + 1), (Nat.choose (n - k) m : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          simp only [g, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
          ring
        rw [hsimp]
        have h2 : ∑ m ∈ Finset.range (n - k + 1), (Nat.choose (n - k) m : ℝ) = (2 : ℝ) ^ (n - k) := by
          exact_mod_cast Nat.sum_range_choose (n - k)
        rw [h2]
      have hg_summable : Summable (fun p : ℕ × ℕ => |g p|) := by
        rw [summable_prod_of_nonneg (fun _ => abs_nonneg _)]
        refine ⟨?_, ?_⟩
        · intro m
          -- For fixed m, |g(m, n)| ≤ |diff n| * 3^n
          refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) hdiff_sum3
          have h1 : |g (m, n)| ≤ ∑' m' : ℕ, |g (m', n)| := by
            have hsm : Summable (fun m' : ℕ => |g (m', n)|) := by
              refine summable_of_ne_finset_zero (s := Finset.range (n - k + 1)) fun m' hm' => ?_
              have hgt : n - k < m' :=
                Nat.lt_of_not_ge (fun hle => hm' (Finset.mem_range.2 (Nat.lt_succ_of_le hle)))
              simp [g, Nat.choose_eq_zero_of_lt hgt]
            exact hsm.le_tsum m (fun _ _ => abs_nonneg _)
          rw [hrow_abs n] at h1
          have hc := choose_mul_two_pow_le_three_pow n k
          calc
            |g (m, n)| ≤ |diff n| * (Nat.choose n k : ℝ) * (2 : ℝ) ^ (n - k) := h1
            _ = |diff n| * ((Nat.choose n k : ℝ) * (2 : ℝ) ^ (n - k)) := by ring
            _ ≤ |diff n| * (3 : ℝ) ^ n := mul_le_mul_of_nonneg_left hc (abs_nonneg _)
        · -- Summing over n first requires swapping; instead use swap prod!
          have hswap : Summable (fun p : ℕ × ℕ => |g (p.2, p.1)|) := by
            rw [summable_prod_of_nonneg (fun _ => abs_nonneg _)]
            refine ⟨fun n => ?_, ?_⟩
            · refine summable_of_ne_finset_zero (s := Finset.range (n - k + 1)) fun m' hm' => ?_
              have hgt : n - k < m' :=
                Nat.lt_of_not_ge (fun hle => hm' (Finset.mem_range.2 (Nat.lt_succ_of_le hle)))
              simp [g, Nat.choose_eq_zero_of_lt hgt]
            · refine Summable.of_nonneg_of_le (fun n => tsum_nonneg fun _ => abs_nonneg _)
                (fun n => ?_) hdiff_sum3
              rw [hrow_abs n]
              calc
                |diff n| * (Nat.choose n k : ℝ) * (2 : ℝ) ^ (n - k)
                    = |diff n| * ((Nat.choose n k : ℝ) * (2 : ℝ) ^ (n - k)) := by ring
                _ ≤ |diff n| * (3 : ℝ) ^ n :=
                    mul_le_mul_of_nonneg_left (choose_mul_two_pow_le_three_pow n k) (abs_nonneg _)
          have hprod : Summable (fun p : ℕ × ℕ => |g p|) :=
            (Equiv.prodComm ℕ ℕ).summable_iff.1 hswap
          exact ((summable_prod_of_nonneg (fun _ => abs_nonneg _)).1 hprod).2
      have hg_s : Summable g := Summable.of_abs hg_summable
      have hcomm : ∑' m : ℕ, ∑' n : ℕ, g (m, n) = ∑' n : ℕ, ∑' m : ℕ, g (m, n) :=
        (Summable.tsum_comm (f := fun m n => g (m, n)) hg_s).symm
      -- Left side = 0 by hmom
      have hlhs : ∑' m : ℕ, ∑' n : ℕ, g (m, n) = 0 := by
        have hall : ∀ m : ℕ, ∑' n : ℕ, g (m, n) = 0 := by
          intro m
          have hcoeff : ∀ n : ℕ, g (m, n) =
              ((-1 : ℝ) ^ m * ((Nat.factorial k : ℝ) * (Nat.factorial m : ℝ))⁻¹) *
                ((Nat.descFactorial n (k + m) : ℝ) * diff n) := by
            intro n
            have hdesc : (Nat.descFactorial n (k + m) : ℝ) =
                (Nat.factorial k : ℝ) * (Nat.factorial m : ℝ) *
                  (Nat.choose n k : ℝ) * (Nat.choose (n - k) m : ℝ) := by
              exact_mod_cast descFactorial_eq_choose_mul n k m
            have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
            have hfm : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
            simp only [g, hdesc]
            field_simp [hfk, hfm]
          simp_rw [hcoeff, tsum_mul_left]
          have hdesc_a : Summable (fun n => (Nat.descFactorial n (k + m) : ℝ) * a n) := by
            refine Summable.of_abs ?_
            have hdom := ha.mul_left ((Nat.factorial k : ℝ) * (Nat.factorial m : ℝ))
            refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) hdom
            have hdesc : (Nat.descFactorial n (k + m) : ℝ) =
                (Nat.factorial k : ℝ) * (Nat.factorial m : ℝ) *
                  (Nat.choose n k : ℝ) * (Nat.choose (n - k) m : ℝ) := by
              exact_mod_cast descFactorial_eq_choose_mul n k m
            have hle1 : (Nat.choose (n - k) m : ℝ) ≤ (2 : ℝ) ^ (n - k) := by
              by_cases hm : m ≤ n - k
              · have h2 : ∑ j ∈ Finset.range (n - k + 1), (Nat.choose (n - k) j : ℝ) =
                    (2 : ℝ) ^ (n - k) := by
                  exact_mod_cast Nat.sum_range_choose (n - k)
                rw [← h2]
                exact Finset.single_le_sum (f := fun j => (Nat.choose (n - k) j : ℝ))
                  (fun _ _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
              · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hm)]
                simp only [Nat.cast_zero]
                positivity
            rw [abs_mul, Nat.abs_cast, hdesc]
            have hc := choose_mul_two_pow_le_three_pow n k
            calc
              (Nat.factorial k : ℝ) * (Nat.factorial m : ℝ) * (Nat.choose n k : ℝ) *
                  (Nat.choose (n - k) m : ℝ) * |a n|
                  ≤ (Nat.factorial k : ℝ) * (Nat.factorial m : ℝ) * (Nat.choose n k : ℝ) *
                      (2 : ℝ) ^ (n - k) * |a n| := by
                    gcongr
              _ = (Nat.factorial k : ℝ) * (Nat.factorial m : ℝ) *
                    (|a n| * ((Nat.choose n k : ℝ) * (2 : ℝ) ^ (n - k))) := by ring
              _ ≤ (Nat.factorial k : ℝ) * (Nat.factorial m : ℝ) * (|a n| * (3 : ℝ) ^ n) := by
                    gcongr
          have hdesc_at : Summable (fun n => (Nat.descFactorial n (k + m) : ℝ) * a_tilde n) := by
            refine Summable.of_abs ?_
            have hdom := ha_tilde.mul_left ((Nat.factorial k : ℝ) * (Nat.factorial m : ℝ))
            refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) hdom
            have hdesc : (Nat.descFactorial n (k + m) : ℝ) =
                (Nat.factorial k : ℝ) * (Nat.factorial m : ℝ) *
                  (Nat.choose n k : ℝ) * (Nat.choose (n - k) m : ℝ) := by
              exact_mod_cast descFactorial_eq_choose_mul n k m
            have hle1 : (Nat.choose (n - k) m : ℝ) ≤ (2 : ℝ) ^ (n - k) := by
              by_cases hm : m ≤ n - k
              · have h2 : ∑ j ∈ Finset.range (n - k + 1), (Nat.choose (n - k) j : ℝ) =
                    (2 : ℝ) ^ (n - k) := by
                  exact_mod_cast Nat.sum_range_choose (n - k)
                rw [← h2]
                exact Finset.single_le_sum (f := fun j => (Nat.choose (n - k) j : ℝ))
                  (fun _ _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
              · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hm)]
                simp only [Nat.cast_zero]
                positivity
            rw [abs_mul, Nat.abs_cast, hdesc]
            have hc := choose_mul_two_pow_le_three_pow n k
            calc
              (Nat.factorial k : ℝ) * (Nat.factorial m : ℝ) * (Nat.choose n k : ℝ) *
                  (Nat.choose (n - k) m : ℝ) * |a_tilde n|
                  ≤ (Nat.factorial k : ℝ) * (Nat.factorial m : ℝ) * (Nat.choose n k : ℝ) *
                      (2 : ℝ) ^ (n - k) * |a_tilde n| := by
                    gcongr
              _ = (Nat.factorial k : ℝ) * (Nat.factorial m : ℝ) *
                    (|a_tilde n| * ((Nat.choose n k : ℝ) * (2 : ℝ) ^ (n - k))) := by ring
              _ ≤ (Nat.factorial k : ℝ) * (Nat.factorial m : ℝ) * (|a_tilde n| * (3 : ℝ) ^ n) := by
                    gcongr
          have hzero : ∑' n : ℕ, (Nat.descFactorial n (k + m) : ℝ) * diff n = 0 := by
            have hrew : (fun n : ℕ => (Nat.descFactorial n (k + m) : ℝ) * diff n) =
                fun n => (Nat.descFactorial n (k + m) : ℝ) * a_tilde n -
                  lam * ((Nat.descFactorial n (k + m) : ℝ) * a n) := by
              funext n; simp only [diff]; ring
            rw [hrew, hdesc_at.tsum_sub (hdesc_a.mul_left lam), tsum_mul_left, hmom (k + m), sub_self]
          rw [hzero, mul_zero]
        simp_rw [hall]
        exact tsum_zero
      -- Right side = diff k by binomial inversion
      have hrhs : ∑' n : ℕ, ∑' m : ℕ, g (m, n) = diff k := by
        have hterm : ∀ n : ℕ, ∑' m : ℕ, g (m, n) = if n = k then diff k else 0 := by
          intro n
          by_cases hnk : n = k
          · subst hnk
            rw [ite_eq_left rfl]
            rw [tsum_eq_single 0]
            · simp [g]
            · intro m hm
              have hpos : 0 < m := Nat.pos_of_ne_zero hm
              simp [g, Nat.choose_eq_zero_of_lt hpos]
          · rw [ite_eq_right hnk]
            by_cases hlt : n < k
            · have hz : ∀ m : ℕ, g (m, n) = 0 := fun m => by simp [g, Nat.choose_eq_zero_of_lt hlt]
              simp_rw [hz]
              exact tsum_zero
            · have hgt : 0 < n - k := by omega
              rw [tsum_eq_sum (s := Finset.range (n - k + 1))]
              · have hbin : ∑ m ∈ Finset.range (n - k + 1), g (m, n) =
                    (Nat.choose n k : ℝ) * diff n *
                      ∑ m ∈ Finset.range (n - k + 1),
                        (-1 : ℝ) ^ m * (1 : ℝ) ^ (n - k - m) * (Nat.choose (n - k) m : ℝ) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun m _ => ?_
                  simp only [g, one_pow, mul_one]
                  ring
                rw [hbin, ← add_pow (-1 : ℝ) (1 : ℝ) (n - k)]
                have hne : n - k ≠ 0 := Nat.ne_of_gt hgt
                simp [hne]
              · intro m hm
                have hgt2 : n - k < m :=
                  Nat.lt_of_not_ge (fun hle => hm (Finset.mem_range.2 (Nat.lt_succ_of_le hle)))
                simp [g, Nat.choose_eq_zero_of_lt hgt2]
        simp_rw [hterm]
        simp
      linarith
    have ha_eq : ∀ k : ℕ, a_tilde k = lam * a k := fun k => sub_eq_zero.1 (hdiff_eq k)
    refine ⟨ha_eq, ?_⟩
    intro hlam hne k
    have hsum_eq : ∑' j : ℕ, a_tilde (j + 1) = lam * ∑' j : ℕ, a (j + 1) := by
      simp_rw [ha_eq, tsum_mul_left]
    rw [ha_eq (k + 1), hsum_eq]
    field_simp [hlam, hne]
  · intro d r β q qt b D dq hq hD hq0 hfkpp
    dsimp only
    have h1 : β / q⁻¹ = β * q := by field_simp [hq0]
    have h2 : gaugeDrift b D (fun i => -dq i / q ^ 2 / q⁻¹) =
        fun i => b i + ∑ j : Fin d, D i j * (dq j / q) := by
      funext i
      unfold gaugeDrift
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp [hq0]
    have h3 : gaugeGrowth r b D q⁻¹ (-qt / q ^ 2) (fun i => -dq i / q ^ 2)
        (fun i j => -hq i j / q ^ 2 + 2 * dq i * dq j / q ^ 3) = β * q := by
      unfold gaugeGrowth diffGen frobInner quadForm
      unfold diffGen frobInner at hfkpp
      have hbd : ∑ i : Fin d, b i * (-dq i / q ^ 2) =
          -(∑ i : Fin d, b i * dq i) / q ^ 2 := by
        rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      have hfrob :
          ∑ i : Fin d, ∑ j : Fin d, D i j * (-hq i j / q ^ 2 + 2 * dq i * dq j / q ^ 3) =
            -(∑ i : Fin d, ∑ j : Fin d, D i j * hq i j) / q ^ 2 +
              (2 / q ^ 3) * ∑ i : Fin d, ∑ j : Fin d, dq i * D i j * dq j := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_div, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      have hquad :
          ∑ i : Fin d, ∑ j : Fin d, (-dq i / q ^ 2) * D i j * (-dq j / q ^ 2) =
            (∑ i : Fin d, ∑ j : Fin d, dq i * D i j * dq j) / q ^ 4 := by
        simp_rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hbd, hfrob, hquad]
      have hqt : qt = -(∑ i : Fin d, b i * dq i + 1 / 2 * ∑ i : Fin d, ∑ j : Fin d, D i j * hq i j +
          r * q - β * q ^ 2) := by linarith
      rw [hqt]
      field_simp [hq0]
      ring
    exact ⟨h1, h2, h3, by linarith⟩

/-- **Theorem 2 (Dated-Pair Carré-du-Champ Inversion & Empty-Clone Multiplier Cancellation, eqs. 6, 7, 9).** -/
theorem thm_2_dated_pair_inversion_and_empty_clone_cancel_proved :
    (∀ {d : ℕ} (v : Fin d → ℝ) (D : Matrix (Fin d) (Fin d) ℝ) (k : ℝ),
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
    (∀ (ν B C_ss C_dt m_s m_dt κ κ' M M' K_int : ℝ),
      ν ≠ 0 → B ≠ 0 → κ ≠ 0 → M ≠ 0 →
      C_ss = m_s → M' = K_int →
      (κ * (B * ν)) / (κ * ν) = B ∧
      (κ' * C_ss + κ * C_dt) - (κ' * m_s + κ * m_dt) = κ * (C_dt - m_dt) ∧
      ((κ' * M + κ * M') - κ * K_int) / (κ * M) = κ' / κ ∧
      (κ' * m_s + κ * m_dt) - (κ' / κ) * (κ * m_s) = κ * m_dt) := by
  refine ⟨?_, ?_⟩
  · intro d v D k hD
    refine ⟨?_, ?_⟩
    · intro f g df dg hf hg
      dsimp only
      have hlin : ∑ i : Fin d, v i * (f * dg i + g * df i) =
          f * (∑ i : Fin d, v i * dg i) + g * (∑ i : Fin d, v i * df i) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      have hfrob :
          frobInner D (fun i j => f * hg i j + g * hf i j + df i * dg j + dg i * df j) =
            f * frobInner D hg + g * frobInner D hf + quadForm D df dg + quadForm D dg df := by
        unfold frobInner quadForm
        simp_rw [mul_add, Finset.sum_add_distrib]
        have h1 : ∑ i : Fin d, ∑ j : Fin d, D i j * (f * hg i j) =
            f * ∑ i : Fin d, ∑ j : Fin d, D i j * hg i j := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; ring
        have h2 : ∑ i : Fin d, ∑ j : Fin d, D i j * (g * hf i j) =
            g * ∑ i : Fin d, ∑ j : Fin d, D i j * hf i j := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; ring
        have h3 : ∑ i : Fin d, ∑ j : Fin d, D i j * (df i * dg j) =
            ∑ i : Fin d, ∑ j : Fin d, df i * D i j * dg j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; ring
        have h4 : ∑ i : Fin d, ∑ j : Fin d, D i j * (dg i * df j) =
            ∑ i : Fin d, ∑ j : Fin d, dg i * D i j * df j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; ring
        rw [h1, h2, h3, h4]
      have hsym : quadForm D dg df = quadForm D df dg := quadForm_symm hD dg df
      unfold diffGen
      rw [hlin, hfrob, hsym]
      ring
    · intro D1 D2 _ _ heq
      ext i j
      have h := heq (Pi.single i 1) (Pi.single j 1)
      simpa [quadForm, Pi.single_apply] using h
  · intro ν B C_ss C_dt m_s m_dt κ κ' M M' K_int hν _ hκ hM hCm hMK
    refine ⟨?_, ?_, ?_, ?_⟩
    · field_simp [hν, hκ]
    · rw [hCm]; ring
    · rw [hMK]; field_simp [hκ, hM]; ring
    · field_simp [hκ]; ring

/-- **Theorem 2 & Section 7.1 (Weighted-Poisson Energy Uniqueness and `ℝ^d` Cutoff Bound, eq. 8).** -/
theorem thm_2_weighted_poisson_uniqueness_and_cutoff_proved :
    (∀ {ι : Type*} [Fintype ι] {d : ℕ}
      (m : ι → ℝ) (D : ι → Matrix (Fin d) (Fin d) ℝ) (dΦ : ι → Fin d → ℝ),
      (∀ x, 0 < m x) →
      (∀ x (u : Fin d → ℝ), u ≠ 0 → 0 < quadForm (D x) u u) →
      (∑ x : ι, m x * quadForm (D x) (dΦ x) (dΦ x)) = 0 →
      ∀ x, dΦ x = 0) ∧
    (∀ (E_K E_tot C M K : ℝ),
      0 ≤ E_K → 0 ≤ E_tot → 0 ≤ C → 0 ≤ M → 0 ≤ K →
      (∀ R : ℝ, 0 < R →
        E_K ≤ 2 * K * Real.sqrt E_tot * Real.sqrt (C ^ 2 * M / R ^ 2)) →
      E_K = 0) := by
  refine ⟨?_, ?_⟩
  · intro ι _ d m D dΦ hm hD hsum x
    have hnonneg : ∀ y ∈ (Finset.univ : Finset ι), 0 ≤ m y * quadForm (D y) (dΦ y) (dΦ y) := by
      intro y _
      by_cases h0 : dΦ y = 0
      · simp [h0, quadForm]
      · exact le_of_lt (mul_pos (hm y) (hD y (dΦ y) h0))
    have hterm : m x * quadForm (D x) (dΦ x) (dΦ x) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsum x (Finset.mem_univ x)
    by_contra hne
    have hpos : 0 < m x * quadForm (D x) (dΦ x) (dΦ x) := mul_pos (hm x) (hD x (dΦ x) hne)
    linarith
  · intro E_K E_tot C M K hEK hEt hC hM hK hbound
    by_contra hne
    have hpos : 0 < E_K := lt_of_le_of_ne hEK (Ne.symm hne)
    let A := 2 * K * Real.sqrt E_tot * C * Real.sqrt M
    have hA : 0 ≤ A := by positivity
    let R := (A + 1) / E_K
    have hR : 0 < R := div_pos (by linarith) hpos
    have hb := hbound R hR
    have hsq : Real.sqrt (C ^ 2 * M / R ^ 2) = C * Real.sqrt M / R := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq hC, Real.sqrt_sq (le_of_lt hR)]
    rw [hsq] at hb
    have hrew : 2 * K * Real.sqrt E_tot * (C * Real.sqrt M / R) = A / R := by
      dsimp only [A]; ring
    rw [hrew] at hb
    have hlt : A / R < E_K := by
      rw [div_lt_iff₀ hR]
      have hmul : E_K * R = A + 1 := mul_div_cancel₀ (A + 1) (ne_of_gt hpos)
      linarith
    linarith

/-- **Theorem 5(i),(ii) (Strict Positivity, Cross-Time Factorization, and Both Exact Gauge Breakers, eqs. 15–19).** -/
theorem thm_5_positive_kernel_and_gauge_breakers_proved :
    (∀ (t : ℝ) (w h : ℝ → ℝ),
      0 < t → ContinuousOn w (Set.Icc 0 t) → ContinuousOn h (Set.Icc 0 t) →
      (∀ s ∈ Set.Icc 0 t, 0 < w s) → h t ≠ 0 →
      0 < 2 * ∫ s in (0 : ℝ)..t, w s * (h s) ^ 2) ∧
    (∀ (M_tt M_tu B : ℝ),
      0 < M_tt → M_tt < 1 → 0 < B →
      let ρ := 1 - M_tt
      let H_tu := M_tu / (1 - ρ)
      let β := B / ρ
      0 < ρ ∧ ρ < 1 ∧ (1 - ρ) * H_tu = M_tu ∧ β * ρ = B) ∧
    ((1 - (1 / 4 : ℝ)) / (1 - (1 / 10 : ℝ)) = 5 / 6) ∧
    (∀ (β ρ B a : ℝ),
      0 < β → 0 < ρ → ρ ≤ 1 → B = β * ρ → a = 2 * β * (1 - ρ) →
      β = B + a / 2 ∧ ρ = B / (B + a / 2)) ∧
    (∀ (a : ℝ) (j : ℕ) (I : ℝ → ℝ),
      Filter.Tendsto (fun h => I h / h) (nhdsWithin 0 (Set.Ioi 0)) (nhds a) →
      Filter.Tendsto (fun h => h⁻¹ ^ j * (I h ^ j / (Nat.factorial j : ℝ) * Real.exp (-I h)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (a ^ j / (Nat.factorial j : ℝ)))) ∧
    (∀ (β h : ℝ), 0 ≤ β → 0 ≤ h → β * h ≤ 1 / 2 →
      |2 * β * h - 2 * Real.log (1 + β * h) - β ^ 2 * h ^ 2| ≤ 2 * (β * h) ^ 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t w h ht hw hh hw_pos hht
    let g : ℝ → ℝ := fun s => w s * (h s) ^ 2
    have hg_cont : ContinuousOn g (Set.Icc 0 t) := hw.mul (hh.pow 2)
    have hgt : 0 < g t := mul_pos (hw_pos t ⟨le_of_lt ht, le_rfl⟩) (sq_pos_of_ne_zero hht)
    have ht_mem : t ∈ Set.Icc (0 : ℝ) t := ⟨le_of_lt ht, le_rfl⟩
    have hnhds : Filter.Tendsto g (nhdsWithin t (Set.Icc 0 t)) (nhds (g t)) :=
      hg_cont t ht_mem
    have hlt : g t / 2 < g t := by linarith
    have hev : ∀ᶠ s in nhdsWithin t (Set.Icc 0 t), g t / 2 < g s :=
      hnhds.eventually (Ioi_mem_nhds hlt)
    rcases Metric.mem_nhdsWithin_iff.1 hev with ⟨δ, hδ_pos, hδ⟩
    let a0 := max (0 : ℝ) (t - δ / 2)
    have ha0_ge : 0 ≤ a0 := le_max_left _ _
    have ha0_lt : a0 < t := max_lt ht (by linarith)
    have hsub1 : Set.Icc (0 : ℝ) a0 ⊆ Set.Icc 0 t :=
      Set.Icc_subset_Icc le_rfl (le_of_lt ha0_lt)
    have hsub2 : Set.Icc a0 t ⊆ Set.Icc 0 t :=
      Set.Icc_subset_Icc ha0_ge le_rfl
    have hint1 : IntervalIntegrable g MeasureTheory.volume 0 a0 :=
      (hg_cont.mono hsub1).intervalIntegrable_of_Icc ha0_ge
    have hint2 : IntervalIntegrable g MeasureTheory.volume a0 t :=
      (hg_cont.mono hsub2).intervalIntegrable_of_Icc (le_of_lt ha0_lt)
    have hsplit : ∫ s in (0 : ℝ)..t, g s =
        (∫ s in (0 : ℝ)..a0, g s) + ∫ s in a0..t, g s :=
      (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
    have h1_nonneg : 0 ≤ ∫ s in (0 : ℝ)..a0, g s := by
      refine intervalIntegral.integral_nonneg ha0_ge fun s hs => ?_
      exact mul_nonneg (le_of_lt (hw_pos s (hsub1 hs))) (sq_nonneg _)
    have h2_ge : (t - a0) * (g t / 2) ≤ ∫ s in a0..t, g s := by
      have hconst : ∫ _ in a0..t, (g t / 2) = (t - a0) * (g t / 2) := by
        simp [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (le_of_lt ha0_lt) intervalIntegrable_const hint2
        fun s hs => ?_
      have hdist : dist s t < δ := by
        rw [Real.dist_eq, abs_lt]
        have hs1 : t - δ / 2 ≤ s := le_trans (le_max_right 0 (t - δ / 2)) hs.1
        constructor <;> linarith [hs.2]
      exact le_of_lt (hδ ⟨hdist, hsub2 hs⟩)
    have h2_pos : 0 < ∫ s in a0..t, g s := by
      have hpos_prod : 0 < (t - a0) * (g t / 2) := mul_pos (by linarith) (by linarith)
      linarith
    linarith
  · intro M_tt M_tu B hM_pos hM_lt hB
    dsimp only
    have h1 : 0 < 1 - M_tt := by linarith
    have h2 : 1 - M_tt < 1 := by linarith
    refine ⟨h1, h2, ?_, ?_⟩
    · have hne : 1 - (1 - M_tt) ≠ 0 := by linarith
      field_simp [hne]
    · have hne : 1 - M_tt ≠ 0 := ne_of_gt h1
      field_simp [hne]
  · norm_num
  · intro β ρ B a hβ hρ _ hB ha
    have h1 : β = B + a / 2 := by rw [hB, ha]; ring
    refine ⟨h1, ?_⟩
    rw [← h1, hB]
    have hne : β ≠ 0 := ne_of_gt hβ
    field_simp [hne]
  · intro a j I hI
    have hid : Filter.Tendsto (fun h : ℝ => h) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
    have hI0 : Filter.Tendsto I (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hmul : Filter.Tendsto (fun h => (I h / h) * h) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (a * 0)) := hI.mul hid
      rw [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      exact div_mul_cancel₀ (I h) (ne_of_gt hh)
    have hI0_neg : Filter.Tendsto (fun h => -I h) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using hI0.neg
    have hexp : Filter.Tendsto (fun h => Real.exp (-I h)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have h := (Real.continuous_exp.tendsto 0).comp hI0_neg
      rw [Real.exp_zero] at h
      exact h
    have hpow : Filter.Tendsto (fun h => (I h / h) ^ j / (Nat.factorial j : ℝ) * Real.exp (-I h))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (a ^ j / (Nat.factorial j : ℝ) * 1)) :=
      ((hI.pow j).div_const _).mul hexp
    rw [mul_one] at hpow
    refine hpow.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    rw [div_pow, inv_pow]
    ring
  · intro β h hβ hh hbh
    let u := β * h
    have hu0 : 0 ≤ u := mul_nonneg hβ hh
    have hu1 : u ≤ 1 / 2 := hbh
    have hrew : 2 * β * h - 2 * Real.log (1 + β * h) - β ^ 2 * h ^ 2 =
        2 * u - 2 * Real.log (1 + u) - u ^ 2 := by
      dsimp only [u]; ring
    rw [hrew]
    let f : ℝ → ℝ := fun x => 2 * x - 2 * Real.log (1 + x) - x ^ 2
    let g : ℝ → ℝ := fun x => f x + 2 * x ^ 3
    have hf_deriv : ∀ x ∈ Set.Icc (0 : ℝ) u,
        HasDerivAt f (-2 * x ^ 2 / (1 + x)) x := by
      intro x hx
      have hpos : 1 + x ≠ 0 := by linarith [hx.1]
      have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
      have h2 : HasDerivAt (fun t : ℝ => 2 * Real.log (1 + t)) (2 * (1 / (1 + x))) x := by
        have hl : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := by
          simpa using ((hasDerivAt_id x).const_add 1).log hpos
        exact hl.const_mul 2
      have h3 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have h4 := (h1.sub h2).sub h3
      convert h4 using 1
      field_simp [hpos]
      ring
    have hf_le : f u ≤ 0 := by
      have hanti : AntitoneOn f (Set.Icc 0 u) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 u)
          (fun x hx => (hf_deriv x hx).continuousAt.continuousWithinAt)
          (fun x hx => (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
          (fun x hx => ?_)
        have hx' := interior_subset hx
        rw [(hf_deriv x hx').deriv]
        have hpos : 0 < 1 + x := by linarith [hx'.1]
        have hnum : -2 * x ^ 2 ≤ 0 := by nlinarith [sq_nonneg x]
        exact div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hpos)
      have h0 : f 0 = 0 := by simp [f]
      simpa [h0] using hanti ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    have hg_ge : 0 ≤ g u := by
      have hg_deriv : ∀ x ∈ Set.Icc (0 : ℝ) u,
          HasDerivAt g (-2 * x ^ 2 / (1 + x) + 6 * x ^ 2) x := by
        intro x hx
        have h3 : HasDerivAt (fun t : ℝ => 2 * t ^ 3) (6 * x ^ 2) x := by
          have := (hasDerivAt_pow 3 x).const_mul 2
          convert this using 1; ring
        exact (hf_deriv x hx).add h3
      have hmono : MonotoneOn g (Set.Icc 0 u) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
          (fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt)
          (fun x hx => (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
          (fun x hx => ?_)
        have hx' := interior_subset hx
        rw [(hg_deriv x hx').deriv]
        have hpos : 0 < 1 + x := by linarith [hx'.1]
        have hdiv : -2 * x ^ 2 / (1 + x) + 6 * x ^ 2 = (4 * x ^ 2 + 6 * x ^ 3) / (1 + x) := by
          field_simp [ne_of_gt hpos]; ring
        rw [hdiv]
        exact div_nonneg (by positivity [hx'.1]) (le_of_lt hpos)
      have h0 : g 0 = 0 := by simp [g, f]
      simpa [h0] using hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    have hlow : -(2 * u ^ 3) ≤ f u := by dsimp only [g] at hg_ge; linarith
    exact abs_le.2 ⟨hlow, by linarith [pow_nonneg hu0 3]⟩

end ClonalLineage

end
