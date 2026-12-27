import Mathlib
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.ShortParseval
import Conjectures.Goldbach.AtgWheelAssembly
import Conjectures.Goldbach.AtgWheelTail
import Conjectures.Goldbach.AtgQuarterMixedSaving
import Conjectures.Goldbach.AtgOriginResidualSaving
import Conjectures.Goldbach.AtgResidualMajor
import Conjectures.Goldbach.AtgMovingMinorVariance
import Conjectures.Goldbach.PerelliPintz1993WeightedGoldbachShortIntervalL2
import Conjectures.Goldbach.GmUnsmoothPsiAp
import Conjectures.Goldbach.DivisorCountSubpower

-- SPDX-License-Identifier: Apache-2.0
/- Alternative F01 proof by local Parseval, rational expansion and finite
   tensor-power majorization. A stronger result for every fixed logarithmic
   exponent precedes the original frozen statement at the end of the file.
   The rational kernel and periodicization adapt AtgShortLossLogSaving.
   The signed transfer adapts AtgQuarterWeightedTransfer. All upstream sources are from
   goldbach-proofs 1b5567f69ed87a0a024d48b93b45e278238026ad.
   Compile this file separately from the shorter solution. -/

-- ArcCore
section
section
namespace GoldbachLocal
open scoped Classical

noncomputable def pole (d c t : ℝ) := d / (d + |t-c|)^2

theorem pole_nonneg {d : ℝ} (hd : 0 < d) (c t : ℝ) : 0 ≤ pole d c t := by
  unfold pole
  positivity

theorem pole_cont {d : ℝ} (hd : 0 < d) (c : ℝ) : Continuous (pole d c) := by
  exact continuous_const.div
    ((continuous_const.add (continuous_id.sub continuous_const).abs).pow 2)
    (fun t => by change (d + |t - c|)^2 ≠ 0; positivity)

theorem pole_mass {d : ℝ} (hd : 0 < d) (c a b : ℝ) (hab : a ≤ b) :
    (∫ t in a..b, pole d c t) ≤ 2 := by
  have hi (x y : ℝ) : IntervalIntegrable (pole d c) MeasureTheory.volume x y :=
    (pole_cont hd c).intervalIntegrable x y
  have left (x : ℝ) (hx : x ≤ c) : (∫ t in x..c, pole d c t) ≤ 1 := by
    have der (t : ℝ) (ht : t ∈ Set.uIcc x c) :
        HasDerivAt (fun s => d / (d + (c-s))) (pole d c t) t := by
      rw [Set.uIcc_of_le hx] at ht
      have h : 0 ≤ c-t := sub_nonneg.mpr ht.2
      simpa only [pole, abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub,
        zero_mul, zero_sub, mul_neg, mul_one, neg_neg] using
        (hasDerivAt_const t d).fun_div (((hasDerivAt_id' t).const_sub c).const_add d)
          (show d + (c-t) ≠ 0 by positivity)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der (hi _ _),
      sub_self, add_zero, div_self hd.ne']
    have : 0 ≤ c-x := sub_nonneg.mpr hx
    exact sub_le_self _ (by positivity)
  have right (x : ℝ) (hx : c ≤ x) : (∫ t in c..x, pole d c t) ≤ 1 := by
    have der (t : ℝ) (ht : t ∈ Set.uIcc c x) :
        HasDerivAt (fun s => (-d) / (d + (s-c))) (pole d c t) t := by
      rw [Set.uIcc_of_le hx] at ht
      have h : 0 ≤ t-c := sub_nonneg.mpr ht.1
      simpa only [pole, abs_of_nonneg h, zero_mul, zero_sub, mul_one, neg_neg] using
        (hasDerivAt_const t (-d)).fun_div (((hasDerivAt_id' t).sub_const c).const_add d)
          (show d + (t-c) ≠ 0 by positivity)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der (hi _ _),
      sub_self, add_zero, neg_div, neg_div, div_self hd.ne']
    have : 0 ≤ x-c := sub_nonneg.mpr hx
    have : 0 ≤ d / (d + (x-c)) := by positivity
    linarith
  refine (intervalIntegral.integral_mono_interval (min_le_left a c) hab (le_max_left b c)
    (Filter.Eventually.of_forall (pole_nonneg hd c)) (hi _ _)).trans ?_
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ c) (hi c _)]
  linarith only [left _ (min_le_right a c), right _ (le_max_right b c)]

theorem pole_near {d c t : ℝ} (hd : 0 < d) (h : |t-c| ≤ d) :
    1 ≤ 4*d*pole d c t := by
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ d + |t-c|) (add_le_add_right h d) 2
  unfold pole
  field_simp
  nlinarith

theorem pole_far {d c t : ℝ} (hd : 0 < d) (h : d ≤ |t-c|) :
    1 ≤ (4/d)*pole d c t * |t-c|^2 := by
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ d + |t-c|) (add_le_add_left h |t-c|) 2
  unfold pole
  field_simp
  nlinarith

end GoldbachLocal
end
section
namespace GoldbachLocal

noncomputable def ex (x : ℝ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))

theorem wing {X Q q : ℕ} {B β : ℝ} {z : ℂ} (hX : (1:ℝ) ≤ Real.log X) (hx : (0:ℝ)<X)
    (hQ : (Q:ℝ) ≤ Real.log X ^ B) (hq : 1 ≤ q) (hqq : q ≤ Q) (hβ : 0 < |β|)
    (hb : |β| ≤ 1/2) (hbQ : |β| ≤ (Q:ℝ)/X)
    (hgeom : ‖∑ n ∈ Finset.Ioc 0 X, ex (β * n)‖ ≤ 1/(2*|β|))
    (hgrh : ‖z - ((ArithmeticFunction.moebius q:ℤ):ℂ)/(q.totient:ℂ) *
      (∑ n ∈ Finset.Icc 1 X, ex ((n:ℝ)*β))‖ ≤ (X:ℝ) * Real.log X ^ (-(2*B:ℝ))) :
    ‖z‖ * |β| * (q.totient:ℝ) ≤ 2 := by
  let S := ∑ n ∈ Finset.Icc 1 X, ex ((n:ℝ)*β)
  let A := ((ArithmeticFunction.moebius q:ℤ):ℂ)/(q.totient:ℂ) * S
  have hφ : (0:ℝ) < q.totient := by
    exact_mod_cast (Nat.totient_pos.mpr (show 0 < q by omega))
  have hφQ : (q.totient : ℝ) ≤ Q := by exact_mod_cast (Nat.totient_le q).trans hqq
  have hl : 0 < Real.log X := by linarith
  have hL := Real.rpow_pos_of_pos hl B
  have hS : ‖S‖ ≤ 1/(2*|β|) := by
    have hI : Finset.Ioc 0 X = Finset.Icc 1 X := by
      ext n
      rw [Finset.mem_Ioc, Finset.mem_Icc]
      omega
    rw [hI] at hgeom
    simpa only [S, mul_comm β] using hgeom
  have hμ : ‖((ArithmeticFunction.moebius q : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q))
  have hmain : ‖A‖ * |β| * (q.totient : ℝ) ≤ 1/2 := by
    unfold A
    rw [norm_mul, norm_div, Complex.norm_natCast]
    calc
      _ ≤ (1 / (q.totient : ℝ)) * (1 / (2*|β|)) * |β| * (q.totient : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul (div_le_div_of_nonneg_right hμ hφ.le) hS (norm_nonneg _) (by positivity))
          hβ.le) hφ.le
      _ = 1/2 := by field_simp
  have herr : ‖z - A‖ * |β| * (q.totient : ℝ) ≤ 1 := by
    have hβL := hbQ.trans (div_le_div_of_nonneg_right hQ hx.le)
    calc
      _ ≤ (X:ℝ) * Real.log X ^ (-(2*B:ℝ)) *
          (Real.log X ^ B / X) * Real.log X ^ B :=
        mul_le_mul (mul_le_mul hgrh hβL hβ.le (by positivity)) (hφQ.trans hQ)
          hφ.le (by positivity)
      _ = 1 := by
        rw [Real.rpow_neg hl.le, two_mul B, Real.rpow_add hl]
        field_simp
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (norm_le_norm_sub_add z A) hβ.le) hφ.le
  linarith only [h, hmain, herr]

end GoldbachLocal
end

section
namespace GoldbachLocal

/-- All major arcs meeting this small window have the same rational centre. -/
theorem center {X Q H : ℕ} (hx : (0:ℝ) < X) (hQ : 1 ≤ Q) (hH : 1 ≤ H)
    (hsep : 100 * (Q:ℝ)^2 ≤ H) (hsep' : 100 * (Q:ℝ)^3 ≤ X) (θ : ℝ) :
    ∃ (q a : ℕ), 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧
      ∀ t ∈ Set.Icc (θ-1/(4*(H:ℝ))) (θ+1/(4*(H:ℝ))),
        t ∈ Set.Ioc (0:ℝ) (1/4) →
        (∃ (r : ℕ) (b : ℤ), 1 ≤ r ∧ (r:ℝ) ≤ Q ∧ b.natAbs.Coprime r ∧
          |t-(b:ℝ)/r| ≤ (Q:ℝ)/X) → |t-(a:ℝ)/q| ≤ (Q:ℝ)/X := by
  let δ := (Q : ℝ)/X
  let ρ := 1/(4*(H : ℝ))
  let hit := fun t : ℝ => ∃ (r : ℕ) (b : ℤ), 1 ≤ r ∧ (r:ℝ) ≤ Q ∧
    b.natAbs.Coprime r ∧ |t-(b:ℝ)/r| ≤ δ
  by_cases h : ∃ t ∈ Set.Icc (θ-ρ) (θ+ρ), t ∈ Set.Ioc (0:ℝ) (1/4) ∧ hit t
  · obtain ⟨u, hu, hu', q, b, hq, hqQ, hcop, hub⟩ := h
    have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hH0 : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
    have hδ : 0 ≤ δ := by unfold δ; positivity
    have hρ : 0 ≤ ρ := by unfold ρ; positivity
    have hd : δ * (Q:ℝ)^2 ≤ 1/100 := by
      unfold δ
      rw [div_mul_eq_mul_div, div_le_iff₀ hx]
      linarith only [hsep']
    have hw : ρ * (Q:ℝ)^2 ≤ 1/400 := by
      unfold ρ
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith only [hsep]
    have hdq : δ * (q:ℝ) ≤ 1/100 :=
      (mul_le_mul_of_nonneg_left (show (q:ℝ) ≤ (Q:ℝ)^2 by nlinarith) hδ).trans hd
    obtain ⟨hu₁,hu₂⟩ := abs_le.mp hub
    have hb : 0 ≤ b := by
      have hab : -δ < (b:ℝ)/q := by linarith only [hu₂, hu'.1]
      have hb' : (-1:ℝ) < b := by linarith only [(lt_div_iff₀ hq0).mp hab, hdq]
      have : (-1:ℤ) < b := by exact_mod_cast hb'
      omega
    have hbcast : (b.natAbs : ℝ) = b := by rw [← Int.cast_natCast, Int.natAbs_of_nonneg hb]
    have hbq : b.natAbs ≤ q := by
      have hab : (b:ℝ)/q ≤ 1/4 + δ := by linarith only [hu₁, hu'.2]
      have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
      have hb' : (b.natAbs : ℝ) ≤ q := by
        linarith only [(div_le_iff₀ hq0).mp hab, hdq, hbcast, hq1]
      exact_mod_cast hb'
    refine ⟨q, b.natAbs, hq, by exact_mod_cast hqQ, hbq, hcop, ?_⟩
    rintro t ht _ ⟨r,c,hr,hrQ,_,hc⟩
    have hr0 : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    obtain ⟨ht₁,ht₂⟩ := abs_le.mp hc
    change θ - ρ ≤ t ∧ t ≤ θ + ρ at ht
    have hdiff : |(b:ℝ)/q - (c:ℝ)/r| ≤ 2*δ + 2*ρ := by
      apply abs_le.mpr
      constructor <;> linarith only [ht.1, ht.2, hu.1, hu.2, hu₁, hu₂, ht₁, ht₂]
    have hqr : (q:ℝ)*r ≤ (Q:ℝ)^2 := by
      rw [sq]; exact mul_le_mul hqQ hrQ hr0.le (by positivity)
    rw [div_sub_div _ _ hq0.ne' hr0.ne', abs_div, abs_of_pos (mul_pos hq0 hr0),
      div_le_iff₀ (mul_pos hq0 hr0)] at hdiff
    have hsmall : |(b:ℝ)*r - (q:ℝ)*c| < 1 := by
      have hbound := hdiff.trans (mul_le_mul_of_nonneg_left hqr (by positivity))
      linarith only [hd,hw,hbound]
    have hzero : |b*(r:ℤ) - (q:ℤ)*c| < 1 := by exact_mod_cast hsmall
    have hcross : b*(r:ℤ) = (q:ℤ)*c := by
      obtain ⟨hl,hr'⟩ := abs_lt.mp hzero
      omega
    have he : (b:ℝ)/q = (c:ℝ)/r := by
      rw [div_eq_div_iff hq0.ne' hr0.ne', mul_comm (c:ℝ)]
      exact_mod_cast hcross
    rw [hbcast, he]
    exact hc
  · refine ⟨1, 0, le_rfl, hQ, by decide, by decide, ?_⟩
    intro t ht ht' hhit
    exact False.elim (h ⟨t, ht, ht', hhit⟩)

end GoldbachLocal
end

section
open Filter Finset Real Chebyshev

namespace GoldbachLocal

noncomputable def prDiff (X : ℕ) (t : ℝ) : ℂ :=
    (∑ k ∈ Finset.Icc 1 X, (ArithmeticFunction.vonMangoldt k : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * k * t)) -
    ∑ k ∈ Finset.Icc 3 (X - 3), ((if k.Prime then Real.log k else 0 : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * k * t)

-- Adapted from Conjectures.Goldbach.AtgRoughPrimePowers in goldbach-proofs
-- (Apache-2.0), retaining the uniform Chebyshev estimate.
private theorem pr_cheb : ∀ᶠ X : ℕ in atTop, psi X - theta X ≤ 2 * √X := by
  have hlog := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 6 by norm_num)).bound
    (show (0 : ℝ) < 1 / 4 by norm_num)
  have hbound : ∀ᶠ x : ℝ in atTop, psi x - theta x ≤ 2 * √x := by
    filter_upwards [eventually_ge_atTop (4 : ℝ), hlog] with x hx hsmall
    have hx1 : 1 ≤ x := by linarith
    have hx0 : 0 < x := by linarith
    have h2 : 0 < log 2 := log_pos (by norm_num)
    have h4 : log 4 = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have hl : log x ≤ 1 / 4 * x ^ (1 / 6 : ℝ) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (log_nonneg hx1),
        abs_of_nonneg (rpow_nonneg hx0.le (1 / 6 : ℝ))] using hsmall
    let N := ⌊log x / log 2⌋₊
    have hN : 2 ≤ N := by
      apply Nat.le_floor
      rw [le_div_iff₀ h2, Nat.cast_ofNat, ← h4]
      exact Real.log_le_log (by norm_num) hx
    have hc : ((Ioc 2 N).card : ℝ) ≤ log x / log 2 := by
      rw [Nat.card_Ioc]
      exact (Nat.cast_le.mpr (Nat.sub_le N 2)).trans
        (Nat.floor_le (div_nonneg (log_nonneg hx1) h2.le))
    have htail : (∑ k ∈ Ioc 2 N, theta (x ^ (1 / (k : ℝ)))) ≤ 1 / 2 * √x := by
      calc
        _ ≤ ∑ _k ∈ Ioc 2 N, log 4 * x ^ (1 / 3 : ℝ) := by
          refine sum_le_sum fun k hk => ?_
          have hk3 : (3 : ℝ) ≤ k := by
            exact_mod_cast (show 3 ≤ k from (mem_Ioc.mp hk).1)
          refine (theta_le_log4_mul_x (rpow_nonneg hx0.le _)).trans ?_
          exact mul_le_mul_of_nonneg_left
            (rpow_le_rpow_of_exponent_le hx1 (one_div_le_one_div_of_le (by norm_num) hk3))
            (log_nonneg (by norm_num))
        _ = ((Ioc 2 N).card : ℝ) * (log 4 * x ^ (1 / 3 : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]
        _ ≤ (log x / log 2) * (log 4 * x ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
        _ = 2 * log x * x ^ (1 / 3 : ℝ) := by
          rw [h4]
          field_simp
        _ ≤ 2 * (1 / 4 * x ^ (1 / 6 : ℝ)) * x ^ (1 / 3 : ℝ) := by
          gcongr
        _ = 1 / 2 * √x := by
          rw [sqrt_eq_rpow, show (1 / 2 : ℝ) = 1 / 6 + 1 / 3 by norm_num,
            Real.rpow_add hx0]
          ring
    rw [psi_eq_theta_add_sum_theta (show 2 ≤ x by linarith), add_sub_cancel_left,
      ← add_sum_Ioc_eq_sum_Icc hN, Nat.cast_ofNat, ← sqrt_eq_rpow]
    have hs : theta (√x) ≤ 3 / 2 * √x :=
      (theta_le_log4_mul_x (sqrt_nonneg x)).trans
        (mul_le_mul_of_nonneg_right (by linarith [Real.log_two_lt_d9]) (sqrt_nonneg x))
    linarith only [hs, htail]
  exact (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually hbound

theorem prDiff_bound : ∀ᶠ X : ℕ in Filter.atTop, ∀ t, ‖prDiff X t‖ ≤ 10 * Real.sqrt X := by
  have hlog := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop (6 : ℕ), pr_cheb,
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually hlog]
    with X hX hcheb hsmall
  intro t
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hlogX : Real.log X ≤ √X := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (log_nonneg hX1), ← Real.sqrt_eq_rpow,
      abs_of_nonneg (Real.sqrt_nonneg _), one_mul] using hsmall
  let A := Finset.Icc 1 X
  let B := Finset.Icc 3 (X - 3)
  let f : ℕ → ℂ := fun k => (ArithmeticFunction.vonMangoldt k : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * k * t)
  have hnorm (k : ℕ) : ‖f k‖ = ArithmeticFunction.vonMangoldt k := by
    dsimp only [f]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.norm_exp]
    simp [Complex.mul_re, Complex.mul_im]
  have hsub : B ⊆ A := by
    intro k hk
    simp only [B, mem_Icc] at hk
    simp only [A, mem_Icc]
    omega
  have hcard : (A \ B).card = 5 := by
    rw [Finset.card_sdiff_of_subset hsub]
    simp only [A, B, Nat.card_Icc]
    omega
  have heq : prDiff X t = (∑ k ∈ A \ B, f k) + ∑ k ∈ B with ¬k.Prime, f k := by
    unfold prDiff
    rw [show (∑ k ∈ Icc 1 X, (ArithmeticFunction.vonMangoldt k : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * k * t)) = (∑ k ∈ A \ B, f k) +
        ∑ k ∈ B, f k from (Finset.sum_sdiff hsub).symm, add_sub_assoc, Finset.sum_filter]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hp : k.Prime
    · simp [hp, f, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [hp, f]
  have hends : ‖∑ k ∈ A \ B, f k‖ ≤ 5 * √X := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _k ∈ A \ B, √X := by
        apply Finset.sum_le_sum
        intro k hk
        have hkA := (Finset.mem_sdiff.mp hk).1
        simp only [A, mem_Icc] at hkA
        rw [hnorm]
        exact ArithmeticFunction.vonMangoldt_le_log.trans
          ((Real.log_le_log (by exact_mod_cast hkA.1) (by exact_mod_cast hkA.2)).trans hlogX)
      _ = _ := by rw [sum_const, nsmul_eq_mul, hcard]; norm_num
  have hmid : ‖∑ k ∈ B with ¬k.Prime, f k‖ ≤ 2 * √X := by
    refine (norm_sum_le _ _).trans (le_trans ?_ hcheb)
    simp only [hnorm]
    rw [psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    intro k hk
    simp only [B, mem_filter, mem_Icc] at hk
    simp only [mem_filter, mem_Ioc]
    exact ⟨⟨by omega, by omega⟩, hk.2⟩
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  linarith only [hends, hmid, Real.sqrt_nonneg (X : ℝ)]

end GoldbachLocal
end

section
namespace GoldbachLocal

noncomputable def model (x : ℕ) : ℝ :=
  if Nat.Coprime x 30 then 15 / 4 else 0

noncomputable def pr (x : ℕ) : ℝ :=
  if x.Prime then Real.log x else 0

noncomputable def wave (n : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ x ∈ Finset.Icc 3 (n - 3), (f x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * x * t)

noncomputable def Z (X : ℕ) := wave X (fun x => pr x - model x)

noncomputable def primeSum (X : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 X, (ArithmeticFunction.vonMangoldt k : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * k * t)

theorem Z_period (X : ℕ) : Function.Periodic (Z X) 1 := by
  intro t
  unfold Z wave
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.ofReal_add, Complex.ofReal_one, mul_add, mul_one, Complex.exp_add,
    mul_comm (2 * (Real.pi : ℂ) * Complex.I) (x : ℂ), Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem triangle {X : ℕ} (hb : ∀ t, ‖prDiff X t‖ ≤ 10 * Real.sqrt X) (t : ℝ) :
    ‖Z X t‖ ≤ ‖primeSum X t‖ + |‖wave X model t‖| + 10 * Real.sqrt X := by
  have hz : Z X t = wave X pr t - wave X model t := by
    simp only [Z, wave, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
  have hd : prDiff X t = primeSum X t - wave X pr t := rfl
  have heq : Z X t = primeSum X t - wave X model t - prDiff X t := by
    rw [hz, hd]
    ring
  rw [heq, abs_of_nonneg (norm_nonneg _)]
  exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (hb t))

end GoldbachLocal
end

section
namespace GoldbachLocal
noncomputable section
open Finset Real Filter MeasureTheory
open scoped Classical

def dark (X Q : ℕ) : Set ℝ :=
  {t : ℝ | ∃ (r : ℕ) (b : ℤ), 1 ≤ r ∧ (r:ℝ) ≤ Q ∧ b.natAbs.Coprime r ∧
    |t - (b:ℝ)/r| ≤ (Q:ℝ)/X}ᶜ

def lowFree (S : Set ℝ) (R τ : ℝ) : Prop :=
  ∀ t ∈ S, ∀ (q a : ℕ), 1 ≤ q → (q:ℝ) ≤ R^6 → a ≤ q → τ < |q*t-(a:ℝ)|

def wideApprox (X Q : ℕ) (B : ℝ) : Prop :=
  ∀ q a : ℕ, 1 ≤ q → q ≤ Q → a.Coprime q → ∀ β : ℝ, |β| ≤ (Q:ℝ)/X →
    ‖primeSum X ((a:ℝ)/q+β) - ((ArithmeticFunction.moebius q:ℤ):ℂ) / (q.totient:ℂ) *
        (∑ n ∈ Icc 1 X, ex ((n:ℝ)*β))‖ ≤ (X:ℝ) * log (X:ℝ)^(-(2*B:ℝ))

def windowInput (T : Set ℝ) (f : ℝ → ℂ) (H : ℕ) (A : ℝ) : Prop :=
  ∀ θ : ℝ, (∫ t in (θ-1/(4*(H:ℝ)))..(θ+1/(4*(H:ℝ))), if t ∈ T then ‖f t‖^2 else 0) ≤ A

def geomRule : Prop := ∀ (X : ℕ) (β : ℝ), 0 < |β| → |β| ≤ 1/2 →
  ‖∑ n ∈ Ioc 0 X, ex (β*n)‖ ≤ 1/(2*|β|)

def modelRule (X : ℕ) : Prop :=
  ∀ t ∈ Set.Ioc (0:ℝ) (1/4), ∃ b ∈ range 31,
    |‖wave X model t‖| * |30*t - (b:ℝ)| ≤ 240
end
end GoldbachLocal
end
end

-- LocalParseval
section
section
open scoped Classical

namespace GoldbachLocal

theorem periodize {S : Set ℝ} (hS : MeasurableSet S) (hs : S ⊆ Set.Ioc (0:ℝ) (1/4))
    {F : ℝ → ℂ} (_hF : Continuous F) (hp : Function.Periodic F 1)
    {δ M : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/4) (_hM : 0 ≤ M)
    (h : ∀ θ : ℝ, (∫ t in (θ-δ)..(θ+δ), if t ∈ S then ‖F t‖^2 else 0) ≤ M) :
    ∃ U : Set ℝ, MeasurableSet U ∧ (∀ t, t ∈ U ↔ t+1 ∈ U) ∧
      (∀ t ∈ Set.Ioc (0:ℝ) 1, t ∈ U ↔ t ∈ S) ∧
      (∀ θ : ℝ, (∫ t in (θ-δ)..(θ+δ), if t ∈ U then ‖F t‖^2 else 0) ≤ M) := by
  let U := (Int.fract : ℝ → ℝ) ⁻¹' S
  refine ⟨U, hS.preimage measurable_fract, ?_, ?_, ?_⟩
  · intro t
    change Int.fract t ∈ S ↔ Int.fract (t+1) ∈ S
    rw [Int.fract_add_one]
  · intro t ht
    change Int.fract t ∈ S ↔ t ∈ S
    rcases ht.2.eq_or_lt with he | hl
    · subst t
      have h₀ : (0 : ℝ) ∉ S := fun h₀ => (lt_irrefl _) (hs h₀).1
      have h₁ : (1 : ℝ) ∉ S := fun h₁ => by linarith [(hs h₁).2]
      simp [h₀, h₁]
    · rw [Int.fract_eq_self.mpr ⟨ht.1.le, hl⟩]
  · intro θ
    -- All points of U in the interval have the same floor as its right endpoint.
    let k : ℤ := ⌊θ + δ⌋
    let g : ℝ → ℝ := fun x => if x ∈ S then ‖F x‖^2 else 0
    calc
      _ = ∫ t in (θ-δ)..(θ+δ), g (t - (k : ℝ)) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by linarith : θ - δ ≤ θ + δ)] at ht
        have hmem : t ∈ U ↔ t - (k : ℝ) ∈ S := by
          change Int.fract t ∈ S ↔ _
          constructor
          · intro htS
            have hk : k = ⌊t⌋ := by
              apply Int.floor_eq_iff.mpr
              have hf := Int.floor_add_fract t
              constructor <;> linarith [ht.1, ht.2, (hs htS).1, (hs htS).2]
            rw [hk]
            exact htS
          · intro htS
            have he := Int.fract_eq_self.mpr
              (And.intro (hs htS).1.le (show t - (k : ℝ) < 1 by linarith [(hs htS).2]))
            rw [Int.fract_sub_intCast] at he
            rwa [he]
        have hper : F (t - (k : ℝ)) = F t := by
          simpa only [zsmul_eq_mul, mul_one] using hp.sub_zsmul_eq (x := t) k
        simp only [g, hmem, hper]
      _ = ∫ t in (θ - (k : ℝ) - δ)..(θ - (k : ℝ) + δ), g t := by
        rw [intervalIntegral.integral_comp_sub_right,
          show θ - δ - (k : ℝ) = θ - (k : ℝ) - δ by linarith,
          show θ + δ - (k : ℝ) = θ - (k : ℝ) + δ by linarith]
      _ ≤ M := h (θ - (k : ℝ))

end GoldbachLocal
end
section
namespace GoldbachLocal
open MeasureTheory
open scoped Classical

noncomputable def four (S : Set ℝ) (Z : ℝ → ℂ) (m : ℕ) :=
  ∫ t, S.indicator (fun u => Z u ^ 2 * Complex.exp
    (((2 * Real.pi * (-(m:ℝ)*u):ℝ):ℂ)*Complex.I)) t ∂(volume.restrict (Set.Ioc (0:ℝ) 1))

def ShortRule : Prop :=
  ∀ {S : Set ℝ}, MeasurableSet S →
    (∀ x : ℝ, x ∈ S ↔ x + 1 ∈ S) →
    ∀ {F G : ℝ → ℂ}, Continuous F → Function.Periodic F 1 →
    Continuous G → Function.Periodic G 1 →
    ∀ (a H : ℕ), 1 ≤ H → ∀ {MF : ℝ}, 0 ≤ MF →
    (∀ θ : ℝ, ∫ β in (θ - 1 / (4 * (H : ℝ)))..(θ + 1 / (4 * (H : ℝ))),
        (if β ∈ S then ‖F β‖ ^ 2 else 0) ≤ MF) →
    ∑ N ∈ Finset.Icc a (a + H),
        ‖∫ β in (0 : ℝ)..1, if β ∈ S then F β * G β * ex (-(N : ℝ) * β) else 0‖ ^ 2 ≤
      (Real.pi ^ 2 / 2) * (H : ℝ) * MF * ∫ θ in (0 : ℝ)..1, ‖G θ‖ ^ 2

theorem window_parseval (rule : ShortRule) {S : Set ℝ} (hS : MeasurableSet S)
    (hs : S ⊆ Set.Ioc (0:ℝ) (1/4)) {Z : ℝ → ℂ} (hz : Continuous Z)
    (hp : Function.Periodic Z 1) (n H : ℕ) (hh : 1 ≤ H) {M A : ℝ}
    (hm : 0 ≤ M) (ha : 0 ≤ A) (he : (∫ t in (0:ℝ)..1, ‖Z t‖^2) ≤ A)
    (h : ∀ θ : ℝ, (∫ t in (θ-1/(4*(H:ℝ)))..(θ+1/(4*(H:ℝ))),
      if t ∈ S then ‖Z t‖^2 else 0) ≤ M) :
    (∑ m ∈ Finset.Icc n (n+H), ‖four S Z m‖^2) ≤ 8*(H:ℝ)*M*A := by
  have hhR : 1 ≤ (H:ℝ) := by exact_mod_cast hh
  have hd : 0 < 1 / (4 * (H : ℝ)) := by positivity
  have hd' : 1 / (4 * (H : ℝ)) ≤ 1/4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨U, hU, hu, hmemb, hw⟩ := periodize hS hs hz hp hd hd' hm h
  have hcoef (m : ℕ) : four S Z m =
      ∫ t in (0 : ℝ)..1, if t ∈ U then Z t * Z t * ex (-(m:ℝ)*t) else 0 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    unfold four
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have hc : (((2 * Real.pi * (-(m:ℝ)*t):ℝ):ℂ)*Complex.I) =
        2 * (Real.pi:ℂ) * Complex.I * ((-(m:ℝ)*t:ℝ):ℂ) := by
      push_cast
      ring
    simp only [Set.indicator, hmemb t ht, pow_two, ex, hc]
  have hπ : Real.pi^2 / 2 ≤ 8 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  simp_rw [hcoef]
  refine (rule hU hu hz hp hz hp n H hh hm hw).trans ?_
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ Real.pi ^ 2 / 2 * (H:ℝ) * M)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hπ (Nat.cast_nonneg H)) hm) ha)

end GoldbachLocal
end
end

-- LayerCost
section
namespace GoldbachLocal
noncomputable section
def width (n L r : ℝ) := r^3 * L^2 / n
def height (n L T : ℝ) := 24000 * n * T / L^2
end
end GoldbachLocal
end

-- Scales
section
namespace GoldbachLocal
open Finset Filter Real
def admissible (d : ℝ) (n W : ℕ) : Prop :=
  (n:ℝ)^d ≤ W ∧ ((2*W:ℕ):ℝ) ≤ n/(Real.log (n:ℝ))^8

private theorem logarithmic_room (a b d : ℝ) (hd : 0 < d) :
    ∀ᶠ x : ℝ in Filter.atTop, a * (Real.log x) ^ b ≤ x ^ d := by
  filter_upwards [((isLittleO_log_rpow_rpow_atTop b hd).const_mul_left a).eventuallyLE,
    Filter.eventually_ge_atTop (0 : ℝ)] with x hx hx0
  exact (le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0 d)] using hx)

theorem sqrt_window (d : ℝ) (hd : d < (1:ℝ)/2) :
    ∀ᶠ n : ℕ in atTop, admissible d n n.sqrt := by
  have tn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have tl := Real.tendsto_log_atTop.comp tn
  have te := (tendsto_rpow_atTop (sub_pos.mpr hd)).comp tn
  filter_upwards [eventually_ge_atTop (1:ℕ), tl.eventually_ge_atTop 1,
    te.eventually_ge_atTop 2, tn.eventually (logarithmic_room 2 (8:ℕ) ((1:ℝ)/2) (by norm_num))]
    with n hn hl he hh
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hlog : 1 ≤ Real.log n := hl
  have hroot : (n:ℝ)^((1:ℝ)/2) = Real.sqrt (n:ℝ) := (Real.sqrt_eq_rpow _).symm
  have hr : (n.sqrt:ℝ) ≤ Real.sqrt n :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast Nat.sqrt_le' n)
  have hs : Real.sqrt (n:ℝ) ≤ (n.sqrt:ℝ)+1 :=
    (Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast (Nat.lt_succ_sqrt' n).le⟩)
  have hr1 : (1:ℝ) ≤ n.sqrt := by
    exact_mod_cast (show 1 ≤ n.sqrt from Nat.le_sqrt.mpr (by omega))
  refine ⟨?_,?_⟩
  · have hprod : 2 * (n:ℝ)^d ≤ Real.sqrt (n:ℝ) := by
      rw [← hroot]
      refine (mul_le_mul_of_nonneg_right (show 2 ≤ (n:ℝ)^((1:ℝ)/2-d) from he)
        (Real.rpow_nonneg hn0.le d)).trans_eq ?_
      rw [← Real.rpow_add hn0, sub_add_cancel]
    linarith only [hr1, hs, hprod]
  · have h₈ : 2*(Real.log n)^8 ≤ Real.sqrt (n:ℝ) := by
      rw [← hroot]
      simpa only [Real.rpow_natCast] using hh
    rw [le_div_iff₀ (by positivity)]
    push_cast
    calc
      _ = (n.sqrt:ℝ) * (2 * (Real.log n)^8) := by ring
      _ ≤ Real.sqrt (n:ℝ) * Real.sqrt (n:ℝ) := by gcongr
      _ = (n:ℝ) := Real.mul_self_sqrt hn0.le

end GoldbachLocal
end

-- Spectrum
section
namespace GoldbachLocal
open MeasureTheory Real Filter Finset
open scoped Classical
noncomputable section

def unitVol : Measure ℝ := volume.restrict (Set.Ioc (0:ℝ) 1)
instance : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance

def localMass (S : Set ℝ) (f : ℝ → ℂ) :=
  ∫ t, S.indicator (fun u => ‖f u‖^2) t ∂unitVol

theorem restricted_energy {f : ℝ → ℂ} {S : Set ℝ} {C : ℝ}
    (hS : MeasurableSet S) (hcap : ∀ t ∈ S, ‖f t‖ ≤ C) :
    localMass S f ≤ unitVol.real S * C^2 := by
  have hi : Integrable (S.indicator (fun _ : ℝ => C^2)) unitVol :=
    (integrable_const _).indicator hS
  unfold localMass
  refine (integral_mono_of_nonneg ?_ hi ?_).trans_eq ?_
  · exact Eventually.of_forall (Set.indicator_nonneg (fun _ _ => sq_nonneg _))
  · apply Eventually.of_forall
    intro t
    by_cases ht : t ∈ S
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
      exact pow_le_pow_left₀ (norm_nonneg _) (hcap t ht) 2
    · simp only [Set.indicator_of_notMem ht, le_refl]
  · rw [integral_indicator_const _ hS, smul_eq_mul]

theorem restricted_global {f : ℝ → ℂ} (hf : Continuous f) (S : Set ℝ) :
    localMass S f ≤ ∫ t, ‖f t‖^2 ∂unitVol := by
  have hi : Integrable (fun t => ‖f t‖^2) unitVol := by
    exact ((hf.norm.pow 2).intervalIntegrable (μ := volume) (0:ℝ) 1).1
  unfold localMass
  refine integral_mono_of_nonneg ?_ hi ?_
  · exact Eventually.of_forall (Set.indicator_nonneg (fun _ _ => sq_nonneg _))
  · exact Eventually.of_forall (fun t => by
      by_cases ht : t ∈ S
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht]
        exact sq_nonneg _)

def CutData (D : ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ X : ℕ, n ≤ X → X ≤ 2*n → (X:ℝ)-n ≤ n/(log n)^8 →
    let L := log (n:ℝ)
    let T := log L
    ∃ (U : Set ℝ) (V : ℝ → Set ℝ),
      MeasurableSet U ∧ U ⊆ Set.Ioc (0:ℝ) (1/4) ∧ (∀ r, MeasurableSet (V r)) ∧
      (∀ r, 1 ≤ r → unitVol.real (U \ V r) ≤ 4*r^6*width n L r) ∧
      (∀ r, 2 ≤ r → lowFree (V r) r (width n L r)) ∧
      (∀ t ∈ U, ‖Z X t‖ ≤ height n L T) ∧ modelRule X ∧
      (∫ t, ‖Z X t‖^2 ∂unitVol) ≤ 48*n*L ∧
      (∀ m : ℕ, n ≤ m → m ≤ X →
         |D m| ≤ ‖four U (Z X) m‖ + 100000000000*n*T^2/L)

def WideInput : Prop :=
  ∀ B : ℝ, 0 < B → ∀ᶠ X : ℕ in atTop, wideApprox X ⌊log X ^ B⌋₊ B
end
end GoldbachLocal
end

-- AdaptiveScales
section
namespace GoldbachLocal.Adaptive
open Real Filter Finset
theorem uniform_ratio {n X Q : ℕ} {B : ℝ} (hn : 0 < (n:ℝ)) (hnx : n ≤ X)
    (hx : X ≤ 2*n) (hl : 1 ≤ log n) (hb : 0 < B)
    (ht : 10 + 4*B ≤ log (log n)) (hq' : (Q:ℝ) ≤ log X ^ B)
    (hphi : ∀ q : ℕ, 1 ≤ q → (q:ℝ)/q.totient ≤ 1 + log q / log 2)
    (q : ℕ) (hq : 1 ≤ q) (hqq : q ≤ Q) :
    (q:ℝ)/q.totient ≤ log (log n)^2 := by
  have hx0 : 0 < (X:ℝ) := hn.trans_le (Nat.cast_le.mpr hnx)
  have hL : 0 < log n := zero_lt_one.trans_le hl
  have hX : 0 < log X := hL.trans_le (Real.log_le_log hn (Nat.cast_le.mpr hnx))
  have hu : log X ≤ 2*log n := by
    have hu := Real.log_le_log hx0 (show (X:ℝ) ≤ 2*n by exact_mod_cast hx)
    rw [Real.log_mul (by norm_num) hn.ne'] at hu
    linarith only [hu,hl,Real.log_two_lt_d9]
  have ht1 : 1 ≤ log (log n) := by linarith only [ht,hb]
  have hu2 : log (log X) ≤ 2*log (log n) := by
    have hv := Real.log_le_log hX hu
    rw [Real.log_mul (by norm_num) hL.ne'] at hv
    linarith only [hv,ht1,Real.log_two_lt_d9]
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hv := Real.log_le_log hq0 ((Nat.cast_le.mpr hqq).trans hq')
  rw [Real.log_rpow hX] at hv
  have hdiv : Real.log q / Real.log 2 ≤ 4*B*log (log n) := by
    have hpos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    apply (div_le_iff₀ hpos).mpr
    have hlow : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have ht0 : 0 < log (log n) := zero_lt_one.trans_le ht1
    linarith only [hv, mul_le_mul_of_nonneg_left hu2 hb.le,
      mul_le_mul_of_nonneg_left hlow (show 0 ≤ 4*B*log (log n) by positivity)]
  exact (hphi q hq).trans (by linarith only [hdiv,ht1,
    mul_le_mul_of_nonneg_right ht (zero_le_one.trans ht1)])

end GoldbachLocal.Adaptive
end

-- AdaptiveKernel
section
/- The local Lebesgue estimate adapts AtgShortLossLogSaving.lean,
   lines 143–316 and 653–704 (goldbach-proofs 1b5567f69ed87a0a024d48b93b45e278238026ad).
   The power-six threshold is replaced by an independent real cutoff. -/

section
namespace GoldbachLocal.Adaptive
open Finset Real MeasureTheory
open scoped Classical
noncomputable section

/-- Away from a small rational the kernel contributes at most a constant times
1/τ in total, since q ≤ 2 φ(q)². -/
private lemma wing_charge {u q φ τ c t : ℝ}
    (hq : 0 < q) (hφ : 0 < φ) (ht : 0 < τ) (hr : q ≤ 2*φ^2)
    (hu : 0 ≤ u) (hu' : u * |t-c| * φ ≤ 2) (hf : τ/q ≤ |t-c|) :
    u^2 ≤ (32/τ) * pole (τ/q) c t := by
  have hd := div_pos ht hq
  have pp := pole_nonneg hd c t
  have h := pole_far hd hf
  rw [div_div_eq_mul_div] at h
  have b := pow_le_pow_left₀ (show 0 ≤ u * |t-c| * φ by positivity) hu' 2
  have p : 0 < |t-c| := hd.trans_le hf
  apply le_of_mul_le_mul_right _ (show 0 < |t-c|^2 * φ^2 by positivity)
  calc
    _ ≤ 4 := by linarith only [b]
    _ ≤ 4 * (4*q/τ * pole (τ/q) c t * |t-c|^2) := by linarith only [h]
    _ = (16/τ * pole (τ/q) c t * |t-c|^2)*q := by ring
    _ ≤ (16/τ * pole (τ/q) c t * |t-c|^2)*(2*φ^2) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = _ := by ring

private def modelKernel (τ t : ℝ) :=
  ∑ b ∈ range 31, pole (τ/30) ((b:ℝ)/30) t

private lemma model_charge {m τ t : ℝ} (hm : 0 ≤ m) (ht : 0 < τ)
    (h : ∃ b ∈ range 31, τ < |30*t - (b:ℝ)| ∧ m * |30*t - (b:ℝ)| ≤ 240) :
    m^2 ≤ 230400/τ * modelKernel τ t := by
  obtain ⟨b,hb,hb',hu⟩ := h
  have eq : |30*t - (b:ℝ)| = 30 * |t - b/30| := by
    rw [show 30*t - (b:ℝ) = 30 * (t-b/30) by ring,abs_mul]
    norm_num
  rw [eq] at hb' hu
  have hd : 0 < τ/30 := by positivity
  have hp := pole_far hd (show τ/30 ≤ |t - b/30| by linarith)
  have hsum : pole (τ/30) ((b:ℝ)/30) t ≤ modelKernel τ t :=
    single_le_sum (f := fun i : ℕ => pole (τ/30) ((i:ℝ)/30) t)
      (fun i _ => pole_nonneg hd _ _) hb
  have hu' : m * |t-b/30| ≤ 8 := by linarith
  have pos : 0 < |t-b/30| := by linarith
  apply le_of_mul_le_mul_right _ (show 0 < |t-b/30|^2 by positivity)
  calc
    _ ≤ 64 := by
      rw [← mul_pow]
      exact (pow_le_pow_left₀ (by positivity) hu' 2).trans (by norm_num)
    _ ≤ 64 * (4/(τ/30) * pole (τ/30) ((b:ℝ)/30) t * |t-b/30|^2) := by
      linarith only [hp]
    _ = 7680 / τ * pole (τ/30) ((b:ℝ)/30) t * |t-b/30|^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul
      (div_le_div_of_nonneg_right (by norm_num) ht.le) hsum
      (pole_nonneg hd _ _) (by positivity)) (sq_nonneg _)

private def charge (τ R C : ℝ) := 96/τ + 4*C^2*τ/R

private lemma point_charge {z p m X C τ R q φ c t : ℝ} {deep : Prop} [Decidable deep]
    (hx : 0 ≤ X) (ht : 0 < τ) (hr : 0 < R) (hq : 0 < q) (hφ : 0 < φ)
    (hratio : q ≤ 2*φ^2)
    (hz : 0 ≤ z) (hp : 0 ≤ p) (hm : 0 ≤ m)
    (hcap : z ≤ C) (htri : z ≤ p + m + 10 * √X)
    (hmodel : ∃ b ∈ range 31, τ < |30*t - (b:ℝ)| ∧ m * |30*t - (b:ℝ)| ≤ 240)
    (hsmall : ¬deep → q ≤ R → τ/q < |t-c|)
    (hwing : ¬deep → τ/q < |t-c| → p * |t-c| * φ ≤ 2) :
    z^2 ≤ 3 * (if deep then p^2 else 0) + 300*X +
        691200/τ * modelKernel τ t + charge τ R C * pole (τ/q) c t := by
  have hd := div_pos ht hq
  have pq := pole_nonneg hd c t
  have hmodel' := model_charge hm ht hmodel
  have htri' : z^2 ≤ 3*p^2 + 3*m^2 + 300*X := by
    nlinarith only [pow_le_pow_left₀ hz htri 2, sq_nonneg (p-m),
      sq_nonneg (p-10*√X),sq_nonneg (m-10*√X),Real.sq_sqrt hx]
  have hpos : 0 ≤ 4*C^2*τ/R*pole (τ/q) c t := by positivity
  have hpos' : 0 ≤ 96/τ*pole (τ/q) c t := by positivity
  unfold charge
  rw [show (691200:ℝ)/τ = 3 * (230400/τ) by ring]
  by_cases h : deep
  · rw [ite_eq_left h]
    linarith only [hmodel',htri',hpos,hpos']
  rw [ite_eq_right h]
  by_cases out : τ/q < |t-c|
  · have w := wing_charge hq hφ ht hratio hp (hwing h out) out.le
    rw [show (96:ℝ)/τ = 3 * (32/τ) by ring]
    linarith only [hmodel',htri',hpos,w]
  have hq' : R < q := lt_of_not_ge (out ∘ hsmall h)
  have i := pole_near hd (le_of_not_gt out)
  have near : z^2 ≤ 4*C^2*τ/R * pole (τ/q) c t := by
    calc
      z^2 ≤ C^2 := pow_le_pow_left₀ hz hcap 2
      _ ≤ C^2 * (4*(τ/q)*pole (τ/q) c t) := le_mul_of_one_le_right (sq_nonneg _) i
      _ = 4*C^2*τ/q * pole (τ/q) c t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hq'.le) pq
  linarith only [near,hpos',hmodel',sq_nonneg m,hx]

end
end GoldbachLocal.Adaptive
end

section
namespace GoldbachLocal.Adaptive
open Finset Real MeasureTheory intervalIntegral
open scoped Classical
noncomputable section

private lemma localized {Z P : ℝ → ℂ} {S T : Set ℝ} {F : ℝ → ℝ}
    {X R τ C q φ c H θ A : ℝ} (hp : Continuous P) (hz : Continuous Z)
    (hs : MeasurableSet S) (ht : MeasurableSet T)
    (hx : 0 ≤ X) (hr : 0 < R) (hd : 0 < τ) (hq : 0 < q)
    (hφ : 0 < φ) (hratio : q ≤ 2*φ^2) (hh : 0 < H)
    (hPP : (∫ t in (θ-1/(4*H))..(θ+1/(4*H)), if t ∈ T then ‖P t‖^2 else 0) ≤ A)
    (hcap : ∀ t ∈ S, ‖Z t‖ ≤ C)
    (htri : ∀ t ∈ S, ‖Z t‖ ≤ ‖P t‖ + |F t| + 10 * √X)
    (hmodel : ∀ t ∈ S, ∃ b ∈ range 31, τ < |30*t - (b:ℝ)| ∧ |F t| * |30*t - (b:ℝ)| ≤ 240)
    (hsmall : ∀ t ∈ S, t ∉ T → q ≤ R → τ/q < |t-c|)
    (hwing : ∀ t ∈ Set.Icc (θ-1/(4*H)) (θ+1/(4*H)), t ∈ S → t ∉ T →
      τ/q < |t-c| → ‖P t‖ * |t-c| * φ ≤ 2) :
    (∫ t in (θ-1/(4*H))..(θ+1/(4*H)), if t ∈ S then ‖Z t‖^2 else 0) ≤
    3*A + 300*X/(2*H) + 50000000/τ + 8*C^2*τ/R := by
  let a := θ-1/(4*H)
  let b := θ+1/(4*H)
  have hab : a ≤ b := by unfold a b; linarith [show 0 < 1/(4*H) by positivity]
  have hd' : 0 < τ/30 := by positivity
  have hq' : 0 < τ/q := by positivity
  have hch : 0 ≤ charge τ R C := by unfold charge; positivity
  have zz : IntervalIntegrable (fun t => if t ∈ S then ‖Z t‖^2 else (0:ℝ)) volume a b :=
    intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp
      ((hz.norm.pow 2).intervalIntegrable a b (μ:=volume))).indicator hs)
  have pp : IntervalIntegrable (fun t => if t ∈ T then ‖P t‖^2 else (0:ℝ)) volume a b :=
    intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp
      ((hp.norm.pow 2).intervalIntegrable a b (μ:=volume))).indicator ht)
  have mk : Continuous (modelKernel τ) :=
    continuous_finsetSum _ (fun i _ => pole_cont hd' ((i:ℝ)/30))
  have mki := mk.intervalIntegrable a b (μ:=volume)
  have pi' := (pole_cont hq' c).intervalIntegrable a b (μ:=volume)
  have mkb : (∫ t in a..b, modelKernel τ t) ≤ 62 := by
    unfold modelKernel
    rw [integral_finsetSum (s:=range 31) (fun (i : ℕ) _ => (pole_cont hd' ((i:ℝ)/30)).intervalIntegrable _ _)]
    refine le_trans (sum_le_sum (g:=fun _ => (2:ℝ)) fun i _ => pole_mass hd' _ _ _ hab) ?_
    norm_num
  have main := ((pp.const_mul 3).add (intervalIntegrable_const (c:=300*X))).add
    (mki.const_mul (691200/τ))
  refine (intervalIntegral.integral_mono_on hab zz
    (main.add (pi'.const_mul (charge τ R C))) ?_).trans ?_
  swap
  · rw [intervalIntegral.integral_add main (pi'.const_mul _),
      intervalIntegral.integral_add ((pp.const_mul 3).add intervalIntegrable_const) (mki.const_mul _),
      intervalIntegral.integral_add (pp.const_mul 3) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    simp only [intervalIntegral.integral_const_mul]
    have hba : (b-a)*(300*X) = 300*X/(2*H) := by unfold a b; ring
    rw [hba]
    have h1 := mul_le_mul_of_nonneg_left mkb (by positivity : (0:ℝ) ≤ 691200/τ)
    have h2 := mul_le_mul_of_nonneg_left (pole_mass hq' c a b hab) hch
    change (∫ t in a..b, if t ∈ T then ‖P t‖^2 else 0) ≤ A at hPP
    unfold charge at h2 ⊢
    simp only [div_eq_mul_inv] at h1 h2 hPP ⊢
    linarith only [h1,h2,hPP,inv_pos.mpr hd]
  · intro t hi
    by_cases h : t ∈ S
    · rw [ite_eq_left h]
      exact point_charge (deep:=t ∈ T) hx hd hr hq hφ hratio
        (norm_nonneg _) (norm_nonneg _) (abs_nonneg _) (hcap t h) (htri t h)
        (hmodel t h) (hsmall t h) (hwing t hi h)
    · have hmod : 0 ≤ modelKernel τ t := sum_nonneg fun _ _ => pole_nonneg hd' _ _
      have hpole := pole_nonneg hq' c t
      rw [ite_eq_right h]
      split <;> positivity
end
end GoldbachLocal.Adaptive
end

namespace GoldbachLocal.Adaptive
open Finset Real MeasureTheory
open scoped Classical
noncomputable section

def freeArc (S : Set ℝ) (r τ : ℝ) : Prop :=
  ∀ t ∈ S, ∀ (q a : ℕ), 1 ≤ q → (q:ℝ) ≤ r → a ≤ q → τ/q < |q*t-(a:ℝ)|

/-- Replace the effective denominator by q²/T⁴. This lets a cutoff
    of width τ/q² at a/q pay for the q/φ(q) ratio without losing an
    entire power of the denominator. -/
theorem rescaled_energy {X Q H : ℕ} {B r τ C A T : ℝ} {S : Set ℝ}
    (hx : (0:ℝ) < X) (hlog : 1 ≤ log X)
    (hQ : 1 ≤ Q) (hQ' : (Q:ℝ) ≤ log X ^ B) (hH : 1 ≤ H)
    (hsep : 100*(Q:ℝ)^2 ≤ H) (hsep' : 100*(Q:ℝ)^3 ≤ X)
    (hr : 30 ≤ r) (ht : 0 < τ) (hlarge : 30 ≤ T^4)
    (hS : MeasurableSet S) (hS' : S ⊆ Set.Ioc (0:ℝ) (1/4)) (hfree : freeArc S r τ)
    (hcap : ∀ t ∈ S, ‖Z X t‖ ≤ C)
    (hmodel : modelRule X) (hpow : ∀ t, ‖prDiff X t‖ ≤ 10 * √X)
    (hsq : ∀ q : ℕ, 1 ≤ q → q ≤ Q → (q:ℝ)/q.totient ≤ T^2) (hg : geomRule)
    (hT : MeasurableSet (dark X Q)) (hap : wideApprox X Q B)
    (hPP : windowInput (dark X Q) (primeSum X) H A) :
    windowInput S (Z X) H
      (3*A + 300*X/(2*(H:ℝ)) + 50000000/(τ/T^4) + 8*C^2*(τ/T^4)/(r^2/T^4)) := by
  intro θ
  obtain ⟨q,a,hq,hqq,ha,hcop,unique⟩ := center hx hQ hH hsep hsep' θ
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hp : (0:ℝ) < q.totient := by exact_mod_cast (Nat.totient_pos.mpr hq)
  have ht4 : 0 < T^4 := by linarith only [hlarge]
  have hrt : 0 < r := by linarith only [hr]
  have hratio : (q:ℝ)^2/T^4 ≤ 2*(q.totient:ℝ)^2 := by
    have hu := (div_le_iff₀ hp).mp (hsq q hq hqq)
    have hv := pow_le_pow_left₀ hqr.le hu 2
    rw [div_le_iff₀ ht4]
    linarith only [hv, mul_nonneg (sq_nonneg (q.totient:ℝ)) ht4.le]
  have hww : Continuous (Z X) := by unfold Z wave; fun_prop
  have hpr : Continuous (primeSum X) := by unfold primeSum; fun_prop
  refine localized (F:=fun t => ‖wave X model t‖) (c:=(a:ℝ)/q)
    hpr hww hS hT hx.le (by positivity) (div_pos ht ht4)
    (div_pos (pow_pos hqr 2) ht4) hp hratio
    (by exact_mod_cast hH : (0:ℝ) < H) (hPP θ) hcap
    (fun t _ => triangle hpow t) ?_ ?_ ?_
  · intro t ht'
    obtain ⟨b,hb,hb'⟩ := hmodel t (hS' ht')
    have hv := hfree t ht' 30 b (by decide) (by norm_num; exact hr)
      (by have := mem_range.mp hb; omega)
    norm_num only [Nat.cast_ofNat] at hv
    exact ⟨b,hb,(div_le_div_of_nonneg_left ht.le (by norm_num) hlarge).trans_lt hv,hb'⟩
  · intro t ht' _ hle
    have hs : (q:ℝ)^2 ≤ r^2 := (div_le_div_iff_of_pos_right ht4).mp hle
    have u := hfree t ht' q a hq (by nlinarith only [hs,hqr,hrt]) ha
    have eq : |(q:ℝ)*t-(a:ℝ)| = |t-(a:ℝ)/q| * q := by
      rw [show (q:ℝ)*t-(a:ℝ)=(t-(a:ℝ)/q)*q by field_simp, abs_mul, abs_of_pos hqr]
    have htn : T ≠ 0 := fun he => by rw [he] at ht4; norm_num at ht4
    rw [show τ/T^4 / ((q:ℝ)^2/T^4) = τ/q/q by field_simp [htn], div_lt_iff₀ hqr, ← eq]
    exact u
  · intro t hi ht' hdeep hf
    have member : ∃ (v : ℕ) (b : ℤ), 1 ≤ v ∧ (v:ℝ) ≤ Q ∧ b.natAbs.Coprime v ∧
        |t-(b:ℝ)/v| ≤ (Q:ℝ)/X := Set.notMem_compl_iff.mp hdeep
    have close := unique t hi (hS' ht') member
    have qone : (1:ℝ) ≤ Q := by exact_mod_cast hQ
    have closest : |t-(a:ℝ)/q| ≤ 1/2 := by
      refine close.trans ((div_le_iff₀ hx).mpr ?_)
      have := le_self_pow₀ qone (show 3 ≠ 0 by decide)
      linarith only [this,qone,hsep']
    have pos : 0 < |t-(a:ℝ)/q| := lt_trans (by positivity) hf
    have approx := hap q a hq hqq hcop _ close
    rw [show (a:ℝ)/q+(t-(a:ℝ)/q)=t by ring] at approx
    exact wing hlog hx hQ' hq hqq pos closest close (hg X _ pos closest) approx

end
end GoldbachLocal.Adaptive
end

-- AdaptiveMoment
section
namespace GoldbachLocal.Adaptive
open Real Filter Finset MeasureTheory
noncomputable section

def radius (n L r : ℝ) := r*L^2/n
def localBound (n L T r : ℝ) := 5000000000*n*T^4/(L^2*r)
def massBound (n L T r : ℝ) := 10000000000*n*r*T^3/L^2
theorem mass_bound {n L T r : ℝ} (hn : 0 < n) (hl : 0 < L) (ht : 0 < T) (hr : 0 < r) :
    16 * radius n L r * T * (height n L T)^2 ≤ massBound n L T r := by
  unfold radius height massBound
  field_simp
  norm_num

end
end GoldbachLocal.Adaptive
end

-- AdaptiveArea
section
namespace GoldbachLocal.Adaptive
open Real MeasureTheory Finset
noncomputable section

def tent (q a : ℕ) (τ : ℝ) : Set ℝ := {t | |q*t-(a:ℝ)| ≤ τ/q}
def fringe (r τ : ℝ) : Set ℝ :=
  ⋃ q ∈ Icc 1 ⌊r⌋₊, ⋃ a ∈ range (q+1), tent q a τ
def retain (r τ : ℝ) := (fringe r τ)ᶜ

theorem tent_meas (q a : ℕ) (τ : ℝ) : MeasurableSet (tent q a τ) :=
  measurableSet_le (f := fun t : ℝ => |q*t-(a:ℝ)|) (by fun_prop) measurable_const

theorem retain_meas (r τ : ℝ) : MeasurableSet (retain r τ) :=
  (Finset.measurableSet_biUnion _ fun q _ =>
    Finset.measurableSet_biUnion _ fun a _ => tent_meas q a τ).compl

theorem retain_clear (r τ : ℝ) : freeArc (retain r τ) r τ := by
  intro t ht q a hq hqr hqa
  exact lt_of_not_ge fun h => ht (Set.mem_iUnion₂.mpr ⟨q,mem_Icc.mpr ⟨hq,Nat.le_floor hqr⟩,
    Set.mem_iUnion₂.mpr ⟨a,mem_range.mpr (by omega),h⟩⟩)

theorem tent_size (q a : ℕ) (hq : 1 ≤ q) (τ : ℝ) (ht : 0 ≤ τ) :
    unitVol.real (tent q a τ) ≤ 2*(τ/q)/q := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have he : tent q a τ = Set.Icc (((a:ℝ)-τ/q)/q) (((a:ℝ)+τ/q)/q) := by
    ext t
    let v := τ/q
    change |q*t-(a:ℝ)| ≤ v ↔ t ∈ Set.Icc (((a:ℝ)-v)/q) (((a:ℝ)+v)/q)
    simp only [abs_le,Set.mem_Icc,div_le_iff₀ hp,le_div_iff₀ hp]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  rw [unitVol,measureReal_restrict_apply (tent_meas _ _ _)]
  refine (measureReal_mono Set.inter_subset_left ?_).trans ?_
  · rw [he]
    exact measure_Icc_lt_top.ne
  · rw [he,Real.volume_real_Icc,show ((a:ℝ)+τ/q)/q-((a:ℝ)-τ/q)/q = 2*(τ/q)/q by ring,
      max_eq_left (by positivity)]

theorem removed_area {r τ L T : ℝ} (hr : 1 ≤ r) (ht : 0 ≤ τ)
    (hT : 1 ≤ T) (hlog : log L = T) (hr3 : r ≤ L^3) (U : Set ℝ) :
    unitVol.real (U \ retain r τ) ≤ 16*τ*T := by
  have sub : U \ retain r τ ⊆ fringe r τ := by
    intro t h
    exact Set.notMem_compl_iff.mp h.2
  refine (measureReal_mono sub).trans ?_
  unfold fringe
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have hc (q : ℕ) (hq : q ∈ Icc 1 ⌊r⌋₊) :
      unitVol.real (⋃ a ∈ range (q+1), tent q a τ) ≤ 4*τ*(q:ℝ)⁻¹ := by
    have h1 := (mem_Icc.mp hq).1
    have hq1 : (1:ℝ) ≤ q := by exact_mod_cast h1
    have hq0 : (0:ℝ) < q := zero_lt_one.trans_le hq1
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (sum_le_sum (g := fun _ => 2*(τ/q)/q) (fun a _ => tent_size q a h1 τ ht)).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    field_simp
    nlinarith only [ht, mul_le_mul_of_nonneg_left hq1 ht]
  refine (sum_le_sum hc).trans ?_
  rw [← mul_sum]
  have hsum : (∑ j ∈ Icc 1 ⌊r⌋₊, (j:ℝ)⁻¹) ≤ 1+log r := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
      Rat.cast_natCast] using harmonic_floor_le_one_add_log r hr
  have hk := Real.log_le_log (zero_lt_one.trans_le hr) hr3
  rw [Real.log_pow, hlog] at hk
  norm_num only [Nat.cast_ofNat] at hk
  have h4 : 1 + log r ≤ 4*T := by linarith only [hT,hk]
  exact (mul_le_mul_of_nonneg_left (hsum.trans h4) (show 0 ≤ 4*τ by positivity)).trans_eq
    (by ring)

end
end GoldbachLocal.Adaptive
end

-- GramPowers
section
/- A finite tensor-power comparison for complex weighted outer products.
   Positive Gram coefficients permit majorization after expansion. -/
namespace GoldbachLocal.High
open Finset
open scoped ComplexConjugate
noncomputable section

variable {ι : Type}

def gram (s : Finset ι) (c : ι → ℂ) (v : ι → ℕ → ℂ) (u w : ℕ) : ℂ :=
  ∑ i ∈ s, c i * v i u * conj (v i w)

lemma swap_four {β : Type} (s : Finset ι) (t : Finset β) (f : β → β → ι → ι → ℝ) :
    (∑ u ∈ t, ∑ w ∈ t, ∑ i ∈ s, ∑ j ∈ s, f u w i j) =
      ∑ i ∈ s, ∑ j ∈ s, ∑ u ∈ t, ∑ w ∈ t, f u w i j := by
  calc
    _ = ∑ e ∈ t ×ˢ t, ∑ a ∈ s ×ˢ s, f e.1 e.2 a.1 a.2 := by simp only [sum_product]
    _ = _ := by rw [sum_comm]; simp only [sum_product]

lemma norm_square (z : ℂ) : ‖z‖^2 = (z * conj z).re := by
  rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma gram_total (s : Finset ι) (t : Finset ℕ) (c : ι → ℂ) (v : ι → ℕ → ℂ) :
    (∑ u ∈ t, ∑ w ∈ t, ‖gram s c v u w‖^2) =
      ∑ i ∈ s, ∑ j ∈ s,
        (c i * conj (c j)).re * ‖∑ u ∈ t, v i u * conj (v j u)‖^2 := by
  let F := fun (u w : ℕ) (i j : ι) =>
    c i * v i u * conj (v i w) * conj (c j * v j u * conj (v j w))
  have hp (u w : ℕ) :
      ‖gram s c v u w‖^2 = ∑ i ∈ s, ∑ j ∈ s, (F u w i j).re := by
    rw [norm_square,gram,map_sum,sum_mul_sum,Complex.re_sum]
    exact sum_congr rfl fun _ _ => Complex.re_sum _ _
  simp_rw [hp]
  rw [swap_four s t (fun u w i j => (F u w i j).re)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  let z := ∑ u ∈ t, v i u * conj (v j u)
  have hF : (∑ u ∈ t, ∑ w ∈ t, F u w i j) = (c i * conj (c j)) * (z * conj z) := by
    unfold z
    rw [map_sum, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun w _ => ?_
    simp only [F,map_mul,starRingEnd_self_apply]
    ring
  simp_rw [← Complex.re_sum]
  rw [hF, Complex.mul_conj', ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]

theorem compare_gram (s : Finset ι) (t : Finset ℕ) (v : ι → ℕ → ℂ)
    (c : ι → ℂ) (d : ι → ℝ) (hd : ∀ i ∈ s, ‖c i‖ ≤ d i) :
    (∑ u ∈ t, ∑ w ∈ t, ‖gram s c v u w‖^2) ≤
      ∑ u ∈ t, ∑ w ∈ t, ‖gram s (fun i => (d i:ℂ)) v u w‖^2 := by
  rw [gram_total,gram_total]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have h := Complex.re_le_norm (c i * conj (c j))
  rw [norm_mul,RCLike.norm_conj] at h
  refine h.trans ?_
  simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_le_mul (hd i hi) (hd j hj) (norm_nonneg _) ((norm_nonneg _).trans (hd i hi))

def words (s : Finset ι) (k : ℕ) := Fintype.piFinset fun _ : Fin k => s
def powers (k : ℕ) (c : ι → ℂ) (i : Fin k → ι) : ℂ := ∏ j, c (i j)
def tensor (k : ℕ) (v : ι → ℕ → ℂ) (i : Fin k → ι) (u : ℕ) : ℂ := ∏ j, v (i j) u

theorem tensor_power (s : Finset ι) (c : ι → ℂ) (v : ι → ℕ → ℂ) (k u w : ℕ) :
    gram s c v u w ^ k = gram (words s k) (powers k c) (tensor k v) u w := by
  simp only [gram, Finset.sum_pow', words, powers, tensor, prod_mul_distrib, map_prod]

theorem compare_moment (s : Finset ι) (t : Finset ℕ) (v : ι → ℕ → ℂ)
    (c : ι → ℂ) (d : ι → ℝ) (hd : ∀ i ∈ s, ‖c i‖ ≤ d i) (k : ℕ) :
    (∑ u ∈ t, ∑ w ∈ t, ‖gram s c v u w‖^(k*2)) ≤
      ∑ u ∈ t, ∑ w ∈ t, ‖gram s (fun i => (d i:ℂ)) v u w‖^(k*2) := by
  let D := fun i : Fin k → ι => ∏ j, d (i j)
  have hm (i : Fin k → ι) (hi : i ∈ words s k) : ‖powers k c i‖ ≤ D i := by
    have hti : ∀ j, i j ∈ s := Fintype.mem_piFinset.mp hi
    unfold powers D
    rw [norm_prod]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hd _ (hti j))
  have he : powers k (fun i => (d i:ℂ)) = fun i => (D i:ℂ) := by
    funext i
    simp only [powers, D, Complex.ofReal_prod]
  simp_rw [pow_mul, ← norm_pow _ k, tensor_power _ _ _ k, he]
  exact compare_gram _ t _ _ _ hm

/-- Average signed lags u-w without extending the original window to
    negative targets. Each nonnegative h≤H has H+1 copies. -/
theorem lag_embedding (H : ℕ) (f : ℕ → ℕ → ℝ) (hf : ∀ u v, 0 ≤ f u v)
    (hshift : ∀ h w, f h 0 = f (h+w) w) :
    ((H:ℝ)+1)*(∑ h ∈ range (H+1), f h 0) ≤
      ∑ u ∈ range (2*(H+1)), ∑ w ∈ range (2*(H+1)), f u w := by
  let t := range (H+1)
  let s := range (2*(H+1))
  let e : ℕ × ℕ → ℕ × ℕ := fun p => (p.1+p.2,p.2)
  have inj : Set.InjOn e (↑(t ×ˢ t) : Set (ℕ × ℕ)) := by
    rintro ⟨i,j⟩ _ ⟨k,l⟩ _ h
    simp only [e,Prod.mk.injEq] at h ⊢
    omega
  have sub : (t ×ˢ t).image e ⊆ s ×ˢ s := by
    intro x hx
    obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp hx
    simp only [mem_product,t,s,mem_range,e] at h ⊢
    omega
  have hz := sum_le_sum_of_injOn (s := t ×ˢ t) (t := s ×ˢ s)
    (f := fun p => f p.1 0) (g := fun p => f p.1 p.2)
    e inj sub (fun p _ => (hshift p.1 p.2).le) (fun p _ _ => hf _ _)
  rw [sum_product,sum_product] at hz
  simpa only [t,s,sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one,
    ← mul_sum] using hz

end
end GoldbachLocal.High
end

-- DivisorMoment
section
/- Positive-frequency majorant. Repetition of moduli, the empty tuple
   and the zero difference are included in the finite counts. -/
namespace GoldbachLocal.High
open Finset
noncomputable section

def mods (Q u v : ℕ) : Finset ℕ :=
  (Icc 1 Q).filter fun q => u % q = v % q

lemma joint_dvd (s : ℕ) (f : Fin s → ℕ) (u v : ℕ)
    (h : ∀ i, u % f i = v % f i) :
    u % (univ.lcm f) = v % (univ.lcm f) := by
  change u ≡ v [MOD univ.lcm f]
  rcases le_total u v with hle|hle
  · apply (Nat.modEq_iff_dvd' hle).mpr
    exact lcm_dvd (fun i _ => (Nat.modEq_iff_dvd' hle).mp (h i))
  · apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' hle).mpr
    exact lcm_dvd (fun i _ => (Nat.modEq_iff_dvd' hle).mp (h i).symm)

theorem divisor_tuples (Q s u v : ℕ) :
    (mods Q u v).card^s ≤ ∑ d ∈ mods (Q^s) u v, d.divisors.card^s := by
  let B := Fintype.piFinset fun _ : Fin s => mods Q u v
  let P := fun d : ℕ => Fintype.piFinset fun _ : Fin s => d.divisors
  have sub : B ⊆ (mods (Q^s) u v).biUnion P := by
    intro f hf
    have hn : ∀ i, f i ∈ mods Q u v := Fintype.mem_piFinset.mp hf
    have hlo : ∀ i, 1 ≤ f i := fun i => (mem_Icc.mp (mem_filter.mp (hn i)).1).1
    have hhi : ∀ i, f i ≤ Q := fun i => (mem_Icc.mp (mem_filter.mp (hn i)).1).2
    have hm : ∀ i, u % f i = v % f i := fun i => (mem_filter.mp (hn i)).2
    let d := univ.lcm f
    have hd : d ≠ 0 := lcm_ne_zero_iff.mpr (fun i _ => (show 0 < f i from hlo i).ne')
    have hb : d ≤ Q^s := by
      have hp : 0 < ∏ i, f i := prod_pos fun i _ => hlo i
      refine (Nat.le_of_dvd hp (lcm_dvd_prod univ f)).trans ?_
      exact (prod_le_prod (g:=fun _ => Q) (fun i _ => hhi i)).trans_eq (by simp)
    refine mem_biUnion.mpr ⟨d,mem_filter.mpr
      ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hd,hb⟩,joint_dvd s f u v hm⟩,?_⟩
    exact Fintype.mem_piFinset.mpr fun i =>
      Nat.mem_divisors.mpr ⟨dvd_lcm (mem_univ i),hd⟩
  have h := (card_le_card sub).trans card_biUnion_le
  simpa only [B,P,Fintype.card_piFinset_const] using h

def residueClass (d M v : ℕ) :=
  (range M).filter fun u => u % d = v % d

lemma residue_count (d M v : ℕ) :
    (residueClass d M v).card ≤ M/d + 1 := by
  let e := fun u : ℕ => u/d
  have sub : (residueClass d M v).image e ⊆ range (M/d+1) := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hu).1).le))
  have hi : Set.InjOn e (↑(residueClass d M v) : Set ℕ) := by
    intro i h j h' he
    have hrs := (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm
    change i/d = j/d at he
    have hh := Nat.mod_add_div i d
    rw [hrs,he,Nat.mod_add_div] at hh
    exact hh.symm
  simpa only [card_range,card_image_of_injOn hi] using card_le_card sub

theorem divisor_sum_column (Q s M v : ℕ) :
    (∑ u ∈ range M, (mods Q u v).card^s) ≤
      ∑ d ∈ Icc 1 (Q^s), (M/d+1)*d.divisors.card^s := by
  refine (sum_le_sum (fun u _ => divisor_tuples Q s u v)).trans ?_
  simp only [mods, sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun d _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (residue_count d M v)

theorem residue_price {d M : ℕ} (hd : 1 ≤ d) (hm : d ≤ M) :
    ((M/d+1:ℕ):ℝ) ≤ 2*M*(d:ℝ)⁻¹ := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [← div_eq_mul_inv,le_div_iff₀ hd']
  exact_mod_cast (show (M/d+1)*d ≤ 2*M by
    rw [Nat.add_mul, one_mul,two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self M d) hm)

theorem divisor_moment (Q s M : ℕ) (hM : Q^s ≤ M)
    (A : ℝ) (hA : 0 ≤ A)
    (ha : ∀ d ∈ Icc 1 (Q^s), (d.divisors.card:ℝ)^s ≤ A) :
    (∑ u ∈ range M, ∑ v ∈ range M, ((mods Q u v).card:ℝ)^s) ≤
      2*(M:ℝ)^2*A*(1+Real.log ((Q^s:ℕ):ℝ)) := by
  have hcol (v : ℕ) :
      (∑ u ∈ range M, ((mods Q u v).card:ℝ)^s) ≤
        2*M*A*(1+Real.log ((Q^s:ℕ):ℝ)) := by
    have hr : (∑ u ∈ range M, ((mods Q u v).card:ℝ)^s) ≤
        ∑ d ∈ Icc 1 (Q^s), ((M/d+1:ℕ):ℝ)*(d.divisors.card:ℝ)^s := by
      exact_mod_cast divisor_sum_column Q s M v
    refine hr.trans ?_
    have hs : (∑ d ∈ Icc 1 (Q^s), (d:ℝ)⁻¹) ≤ 1+Real.log ((Q^s:ℕ):ℝ) := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
        Rat.cast_natCast] using harmonic_le_one_add_log (Q^s)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*M*A by positivity))
    rw [mul_sum]
    refine sum_le_sum fun d hd => ?_
    obtain ⟨hd1,hd2⟩ := mem_Icc.mp hd
    refine (mul_le_mul (residue_price hd1 (hd2.trans hM)) (ha d hd)
      (by positivity) (by positivity)).trans_eq ?_
    ring
  rw [sum_comm]
  refine (sum_le_sum (g := fun _ => 2*M*A*(1+Real.log ((Q^s:ℕ):ℝ))) (fun v _ => hcol v)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  ring

end
end GoldbachLocal.High
end

-- RationalGram
section
namespace GoldbachLocal.High
open Finset
open scoped ComplexConjugate
noncomputable section

abbrev Label := Σ _ : ℕ, ℕ

def grid (Q : ℕ) : Finset Label := (Icc 1 Q).sigma (fun q => range q)
def phase (x : ℝ) := Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
def basis (i : Label) (u : ℕ) := phase (-(u:ℝ)*(i.2/(i.1:ℝ)))
def base (q u v : ℕ) : ℂ :=
  Complex.exp ((((v:ℂ)-u)/q) * (2*Real.pi*Complex.I))
def coeff (Q : ℕ) (c : Label → ℂ) (h : ℕ) :=
  ∑ i ∈ grid Q, c i * phase (-(h:ℝ)*(i.2/(i.1:ℝ)))

lemma phase_conj (t : ℝ) : conj (phase t) = phase (-t) := by
  unfold phase
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma gram_phase (Q : ℕ) (c : Label → ℂ) (u v : ℕ) :
    gram (grid Q) c basis u v =
      ∑ i ∈ grid Q, c i * phase (((v:ℝ)-u)*(i.2/(i.1:ℝ))) := by
  refine sum_congr rfl fun i _ => ?_
  unfold basis
  rw [mul_assoc,phase_conj,← phase_add]
  congr 2
  ring

lemma basis_power (q a u v : ℕ) :
    phase (((v:ℝ)-u)*(a/(q:ℝ))) = base q u v ^ a := by
  unfold phase base
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem root_iff (q u v : ℕ) (hq : 1 ≤ q) :
    base q u v = 1 ↔ u % q = v % q := by
  have hq0 : (q:ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  change _ ↔ u ≡ v [MOD q]
  rw [base, Complex.exp_eq_one_iff, Nat.modEq_iff_dvd]
  constructor
  · rintro ⟨z,hz⟩
    have h := mul_right_cancel₀ Complex.two_pi_I_ne_zero hz
    have he : (v:ℂ)-u = (q:ℂ)*z := by
      rw [div_eq_iff hq0,mul_comm] at h
      exact h
    exact ⟨z,by exact_mod_cast he⟩
  · rintro ⟨z,hz⟩
    have he : (v:ℂ)-u = (q:ℂ)*z := by exact_mod_cast hz
    refine ⟨z,?_⟩
    rw [he,mul_div_cancel_left₀ _ hq0]

lemma base_period (q u v : ℕ) (hq : 1 ≤ q) : base q u v ^ q = 1 := by
  have hq0 : (q:ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  unfold base
  rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I ((v:ℤ)-u)]
  congr 1
  push_cast
  field_simp

lemma complete_period (A : ℝ) (q u v : ℕ) (hq : 1 ≤ q) :
    (∑ a ∈ range q, ((A/(q:ℝ):ℝ):ℂ)*phase (((v:ℝ)-u)*(a/(q:ℝ)))) =
      if u % q = v % q then (A:ℂ) else 0 := by
  simp_rw [basis_power]
  rw [← mul_sum]
  by_cases h : u % q = v % q
  · have hq0 : (q:ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    rw [ite_eq_left h,(root_iff q u v hq).mpr h]
    simp only [one_pow,sum_const,card_range,nsmul_eq_mul,mul_one]
    push_cast
    field_simp
  · have hn : base q u v ≠ 1 := mt (root_iff q u v hq).mp h
    have hg := geom_sum_mul (base q u v) q
    rw [base_period q u v hq, sub_self] at hg
    rw [ite_eq_right h, (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hn), mul_zero]

theorem positive_grid (Q u v : ℕ) (A : ℝ) :
    gram (grid Q) (fun i => ((A/(i.1:ℝ):ℝ):ℂ)) basis u v =
      ((mods Q u v).card:ℂ)*A := by
  rw [gram_phase, grid, sum_sigma,mods, ← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun q hq => ?_
  exact complete_period A q u v (mem_Icc.mp hq).1

theorem lag_shift (Q : ℕ) (c : Label → ℂ) (h w : ℕ) :
    gram (grid Q) c basis h 0 = gram (grid Q) c basis (h+w) w := by
  rw [gram_phase,gram_phase]
  refine sum_congr rfl fun i _ => ?_
  push_cast
  rw [show (w:ℝ)-(h+w) = 0-h by ring]

theorem lag_zero (Q : ℕ) (c : Label → ℂ) (h : ℕ) :
    gram (grid Q) c basis h 0 = coeff Q c h := by
  simp only [gram_phase, coeff, Nat.cast_zero,zero_sub]

theorem grid_moment (Q H k : ℕ) (A L : ℝ) (c : Label → ℂ) (hA : 0 ≤ A)
    (hL : 0 ≤ L) (hm : Q^(k*2) ≤ 2*(H+1))
    (hdiv : ∀ d ∈ Icc 1 (Q^(k*2)), (d.divisors.card:ℝ)^(k*2) ≤ L)
    (hlog : 1+Real.log ((Q^(k*2):ℕ):ℝ) ≤ L)
    (hc : ∀ i ∈ grid Q, ‖c i‖ ≤ A/(i.1:ℝ)) :
    (∑ h ∈ range (H+1), ‖coeff Q c h‖^(k*2)) ≤
      8*((H:ℝ)+1)*A^(k*2)*L^2 := by
  let M := 2*(H+1)
  let s := k*2
  have h₀ := lag_embedding H (fun u v => ‖gram (grid Q) c basis u v‖^s)
    (fun _ _ => by positivity) (fun h w => by rw [lag_shift Q c h w])
  simp_rw [lag_zero] at h₀
  have h₁ := h₀.trans (compare_moment (grid Q) (range M) basis c (fun i => A/(i.1:ℝ)) hc k)
  simp_rw [positive_grid, norm_mul, Complex.norm_natCast, Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hA, mul_pow, ← sum_mul] at h₁
  have h₂ := divisor_moment Q s M hm L hL hdiv
  have h₃ : (∑ u ∈ range M, ∑ v ∈ range M, ((mods Q u v).card:ℝ)^s) ≤ 2*(M:ℝ)^2*L*L :=
    h₂.trans (mul_le_mul_of_nonneg_left hlog (by positivity))
  apply le_of_mul_le_mul_left _ (show 0 < (H:ℝ)+1 by positivity)
  refine (h₁.trans (mul_le_mul_of_nonneg_right h₃ (by positivity))).trans_eq ?_
  unfold M
  push_cast
  ring

end
end GoldbachLocal.High
end

-- Pieces
section
/- Disjoint measurable pieces indexed by the least denominator. No
   coprimality assumption on the fraction is needed. -/
namespace GoldbachLocal.High
open GoldbachLocal.Adaptive Finset MeasureTheory
open scoped Classical
noncomputable section

def piece (U : Set ℝ) (τ : ℝ) (i : Label) :=
  (U ∩ tent i.1 i.2 τ) \ fringe ((i.1 - 1:ℕ):ℝ) τ

lemma piece_meas {U : Set ℝ} (hU : MeasurableSet U) (τ : ℝ) (i : Label) :
    MeasurableSet (piece U τ i) := by
  have h := (retain_meas ((i.1-1:ℕ):ℝ) τ).compl
  rw [retain, compl_compl] at h
  exact (hU.inter (tent_meas _ _ _)).diff h

lemma limb {t r τ : ℝ} :
    t ∈ fringe r τ ↔ ∃ q : ℕ, 1 ≤ q ∧ q ≤ ⌊r⌋₊ ∧ ∃ a : ℕ, a ≤ q ∧ t ∈ tent q a τ := by
  simp only [fringe,Set.mem_iUnion,mem_Icc,mem_range,Nat.lt_succ_iff,exists_prop,and_assoc]

lemma in_grid {Q : ℕ} {i : Label} (hi : i ∈ grid Q) : 1 ≤ i.1 ∧ i.1 ≤ Q ∧ i.2 < i.1 := by
  simpa only [grid, mem_sigma, mem_Icc, mem_range,and_assoc] using hi

lemma tent_bound {q a : ℕ} {t τ : ℝ} (hq : 1 ≤ q) (ht : t ∈ tent q a τ) :
    |q*t-(a:ℝ)| ≤ τ := by
  have h1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hp := zero_lt_one.trans_le h1
  have he := (le_div_iff₀ hp).mp (show |q*t-(a:ℝ)| ≤ τ/q from ht)
  exact (le_mul_of_one_le_right (abs_nonneg _) h1).trans he

lemma tent_distance {q a : ℕ} {t τ : ℝ} (hq : 1 ≤ q) (ht : t ∈ tent q a τ) :
    |t-(a:ℝ)/q| ≤ τ := by
  have h1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hp := zero_lt_one.trans_le h1
  have he := tent_bound hq ht
  rw [show (q:ℝ)*t-a=(t-(a:ℝ)/q)*q by field_simp,abs_mul,abs_of_pos hp] at he
  exact (le_mul_of_one_le_right (abs_nonneg _) h1).trans he

lemma piece_cover {U : Set ℝ} (hu : U ⊆ Set.Ioc (0:ℝ) (1/4)) (r τ : ℝ) (ht : τ ≤ 1/4) :
    U \ retain r τ = ⋃ i ∈ grid ⌊r⌋₊, piece U τ i := by
  ext t
  constructor
  · rintro ⟨htu,hx⟩
    have hx' : t ∈ fringe r τ := Set.notMem_compl_iff.mp hx
    have hex := limb.mp hx'
    let q := Nat.find hex
    obtain ⟨hq,hqr,a,hqa,hat⟩ := Nat.find_spec hex
    have hq' : a < q := by
      change a ≤ q at hqa
      by_contra! h
      have he : a = q := by omega
      have hv := tent_bound hq hat
      have ht' := (hu htu).2
      have hp : (1:ℝ) ≤ q := by exact_mod_cast hq
      change |(q:ℝ)*t-(a:ℝ)| ≤ τ at hv
      rw [he] at hv
      nlinarith only [(abs_le.mp hv).1,ht,ht',hp]
    refine Set.mem_iUnion₂.mpr ⟨⟨q,a⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨hq,hqr⟩,mem_range.mpr hq'⟩,
      ⟨htu,hat⟩,?_⟩
    intro hlow
    obtain ⟨p,hp,hpq,b,hb,hbt⟩ := limb.mp hlow
    change p ≤ ⌊((q-1:ℕ):ℝ)⌋₊ at hpq
    rw [Nat.floor_natCast] at hpq
    have hpq' : p < q := by unfold q at *; omega
    exact Nat.find_min hex hpq' ⟨hp,hpq'.le.trans hqr,b,hb,hbt⟩
  · intro hx
    obtain ⟨i,hi,hp⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨hq,hqr,hqa⟩ := in_grid hi
    exact ⟨hp.1.1,fun hn => hn (limb.mpr ⟨i.1,hq,hqr,i.2,hqa.le,hp.1.2⟩)⟩

lemma first_denom {Q : ℕ} {U : Set ℝ} {t τ : ℝ} {i j : Label}
    (hj : j ∈ grid Q) (hi : t ∈ piece U τ i) (hj' : t ∈ piece U τ j) : i.1 ≤ j.1 := by
  obtain ⟨hq,_,ha⟩ := in_grid hj
  by_contra! h
  apply hi.2
  exact limb.mpr ⟨j.1,hq,by rw [Nat.floor_natCast]; omega,j.2,ha.le,hj'.1.2⟩

theorem disjoint_pieces (Q : ℕ) (U : Set ℝ) {τ : ℝ} (ht : τ ≤ 1/4) :
    Set.PairwiseDisjoint (↑(grid Q)) (piece U τ) := by
  rintro ⟨q,a⟩ hi ⟨p,b⟩ hj hne
  apply Set.disjoint_left.mpr
  intro t h1 h2
  have he : q = p := Nat.le_antisymm (first_denom hj h1 h2) (first_denom hi h2 h1)
  subst p
  have ha : |(q:ℝ)*t-a| ≤ τ := tent_bound (in_grid hi).1 h1.1.2
  have hb : |(q:ℝ)*t-b| ≤ τ := tent_bound (in_grid hj).1 h2.1.2
  rcases lt_trichotomy a b with hab|hab|hab
  · have h : (a:ℝ)+1 ≤ b := by exact_mod_cast hab
    linarith only [h,ht,(abs_le.mp ha).2,(abs_le.mp hb).1]
  · exact hne (by rw [hab])
  · have h : (b:ℝ)+1 ≤ a := by exact_mod_cast hab
    linarith only [h,ht,(abs_le.mp hb).2,(abs_le.mp ha).1]

theorem piece_retains {U : Set ℝ} {τ : ℝ} {i : Label} {r v : ℝ}
    (hr : r ≤ ((i.1-1:ℕ):ℝ)) (hv : v ≤ τ) :
    piece U τ i ⊆ retain r v := by
  intro t ht hm
  apply ht.2
  obtain ⟨q,hq,hqr,a,ha,hx⟩ := limb.mp hm
  exact limb.mpr ⟨q,hq,hqr.trans (Nat.floor_mono hr),a,ha,le_trans hx
    (div_le_div_of_nonneg_right hv (Nat.cast_nonneg q))⟩

end
end GoldbachLocal.High
end

-- PieceIntegrals
section
namespace GoldbachLocal.High
open GoldbachLocal.Adaptive Finset Real MeasureTheory Filter
open scoped Classical
noncomputable section

lemma integrable_unit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : Continuous f) : Integrable f unitVol :=
  (hf.intervalIntegrable (μ := volume) 0 1).1

def signal (f : ℝ → ℂ) (m : ℕ) (t : ℝ) := f t ^ 2 * phase (-(m:ℝ)*t)

lemma signal_cont {f : ℝ → ℂ} (hf : Continuous f) (m : ℕ) : Continuous (signal f m) := by
  unfold signal phase
  fun_prop

lemma four_on {S : Set ℝ} (hS : MeasurableSet S) (f : ℝ → ℂ) (m : ℕ) :
    four S f m = ∫ t in S, signal f m t ∂unitVol :=
  integral_indicator hS

lemma mass_on {S : Set ℝ} (hS : MeasurableSet S) (f : ℝ → ℂ) :
    localMass S f = ∫ t in S, ‖f t‖^2 ∂unitVol :=
  integral_indicator hS

lemma phase_unit (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma phase_small (x y : ℝ) : ‖phase x - phase y‖ ≤ 8*|x-y| := by
  have hv : ‖phase (x-y) - 1‖ ≤ ‖(2*Real.pi*(x-y):ℝ)‖ := by
    unfold phase
    rw [mul_comm _ Complex.I]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)] at hv
  have he : phase x-phase y = (phase (x-y)-1)*phase y := by
    rw [sub_mul,one_mul,← phase_add,sub_add_cancel]
  rw [he,norm_mul,phase_unit,mul_one]
  exact hv.trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _))

lemma four_paid {S : Set ℝ} {f : ℝ → ℂ} (hf : Continuous f) (hS : MeasurableSet S) (m : ℕ) :
    ‖four S f m‖ ≤ localMass S f := by
  rw [four_on hS,mass_on hS]
  refine norm_integral_le_of_norm_le (integrable_unit (hf.norm.pow 2)).integrableOn ?_
  exact Eventually.of_forall fun t => by
    simp only [signal,norm_mul,norm_pow,phase_unit,mul_one,le_refl]

theorem phase_variation {S : Set ℝ} {f : ℝ → ℂ} (hf : Continuous f) (hS : MeasurableSet S)
    {τ c : ℝ} (hc : ∀ t ∈ S, |t-c| ≤ τ) (n h H : ℕ) (hh : h ≤ H) :
    ‖four S f (n+h) - four S f n * phase (-(h:ℝ)*c)‖ ≤
      8*(H:ℝ)*τ * localMass S f := by
  have hi (m : ℕ) : IntegrableOn (signal f m) S unitVol :=
    (integrable_unit (signal_cont hf m)).integrableOn
  have hi' : IntegrableOn (fun t => ‖f t‖^2) S unitVol :=
    (integrable_unit (hf.norm.pow 2)).integrableOn
  have hj : IntegrableOn (fun t => 8*(H:ℝ)*τ * ‖f t‖^2) S unitVol :=
    Integrable.const_mul hi' _
  rw [four_on hS,four_on hS,mass_on hS,← integral_mul_const,← integral_const_mul,
    ← integral_sub (hi _) ((hi _).mul_const _)]
  refine norm_integral_le_of_norm_le hj ?_
  filter_upwards [ae_restrict_mem hS] with t ht
  have he : signal f (n+h) t - signal f n t * phase (-(h:ℝ)*c) =
      f t^2 * phase (-(n:ℝ)*t) * (phase (-(h:ℝ)*t) - phase (-(h:ℝ)*c)) := by
    unfold signal
    rw [mul_sub]
    push_cast
    rw [show -((n:ℝ)+h)*t = -(n:ℝ)*t + -(h:ℝ)*t by ring, phase_add]
    ring
  rw [he,norm_mul,norm_mul,norm_pow,phase_unit,mul_one,mul_comm (‖f t‖^2)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  refine (phase_small _ _).trans ?_
  rw [← mul_sub,abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg h),← mul_assoc]
  exact mul_le_mul (by exact_mod_cast Nat.mul_le_mul_left 8 hh) (hc t ht)
    (abs_nonneg _) (by positivity)

def centers (U : Set ℝ) (τ : ℝ) (f : ℝ → ℂ) (n : ℕ) (i : Label) :=
  four (piece U τ i) f n

theorem combined_variation {U : Set ℝ} (hu : U ⊆ Set.Ioc (0:ℝ) (1/4)) (hU : MeasurableSet U)
    {f : ℝ → ℂ} (hf : Continuous f) (n h H : ℕ) (hh : h ≤ H) (r : ℝ)
    {τ : ℝ} (ht : τ ≤ 1/4) (ht0 : 0 ≤ τ) :
    ‖four U f (n+h) - four (U ∩ retain r τ) f (n+h) -
      coeff ⌊r⌋₊ (centers U τ f n) h‖ ≤
      8*(H:ℝ)*τ * (∫ t, ‖f t‖^2 ∂unitVol) := by
  let P := piece U τ
  let I := grid ⌊r⌋₊
  have hP : ∀ i, MeasurableSet (P i) := piece_meas hU τ
  have hm := retain_meas r τ
  have hdis : Set.PairwiseDisjoint (↑I) P := disjoint_pieces _ _ ht
  have he : four U f (n+h) - four (U ∩ retain r τ) f (n+h) =
      ∑ i ∈ I, four (P i) f (n+h) := by
    have int := integrable_unit (signal_cont hf (n+h))
    rw [four_on hU,four_on (hU.inter hm),← integral_inter_add_sdiff hm (int.integrableOn (s:=U)),
      show ∀ x y : ℂ, x+y-x=y by intros; ring, piece_cover hu r τ ht]
    rw [integral_biUnion_finset I (fun i _ => hP i) hdis (fun _ _ => int.integrableOn)]
    exact sum_congr rfl fun i _ => (four_on (hP i) _ _).symm
  have hsum : (∑ i ∈ I, localMass (P i) f) ≤ ∫ t, ‖f t‖^2 ∂unitVol := by
    have int : Integrable (fun t => ‖f t‖^2) unitVol := integrable_unit (hf.norm.pow 2)
    refine le_trans ?_ (restricted_global hf (U \ retain r τ))
    rw [mass_on (hU.diff hm),piece_cover hu r τ ht,
      integral_biUnion_finset I (fun i _ => hP i) hdis (fun _ _ => int.integrableOn)]
    exact le_of_eq (sum_congr rfl fun i _ => mass_on (hP i) f)
  unfold coeff
  rw [he]
  change ‖(∑ i ∈ I, four (P i) f (n+h)) -
    ∑ i ∈ I, four (P i) f n * phase (-(h:ℝ)*(i.2/(i.1:ℝ)))‖ ≤ _
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 8*(H:ℝ)*τ))
  rw [mul_sum]
  refine sum_le_sum fun i hi => phase_variation hf (hP i) ?_ _ _ _ hh
  exact fun _ h => tent_distance (in_grid hi).1 h.1.2

theorem mass_from_interval {S : Set ℝ} (hs : S ⊆ Set.Ioc (0:ℝ) (1/4))
    {f : ℝ → ℂ} {H : ℕ} {M τ c : ℝ}
    (hτ : τ < 1/(4*(H:ℝ))) (hd : ∀ t ∈ S, |t-c| ≤ τ)
    (hw : windowInput S f H M) : localMass S f ≤ M := by
  let g := S.indicator fun t => ‖f t‖^2
  let d := 1/(4*(H:ℝ))
  have hd0 : 0 ≤ d := by unfold d; positivity
  have hn (t : ℝ) (ht : t ∉ Set.Ioc (0:ℝ) 1) : g t = 0 :=
    Set.indicator_of_notMem (fun e => ht ⟨(hs e).1,(hs e).2.trans (by norm_num)⟩) _
  have hf (t : ℝ) (ht : t ∉ Set.Ioc (c-d) (c+d)) : g t = 0 := by
    refine Set.indicator_of_notMem (fun h => ht ?_) _
    have h1 : |t-c| < d := (hd t h).trans_lt hτ
    exact ⟨by linarith [(abs_lt.mp h1).1],by linarith [(abs_lt.mp h1).2]⟩
  have hh := hw c
  rw [intervalIntegral.integral_of_le (show c-d ≤ c+d by linarith)] at hh
  change (∫ t in Set.Ioc (c-d) (c+d), g t) ≤ M at hh
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hf] at hh
  change (∫ t in Set.Ioc (0:ℝ) 1, g t) ≤ M
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero hn]

end
end GoldbachLocal.High
end

-- PiecePrice
section
/- Mass of one grouped rational arc. The factors T and L are loglog n
   and log n. No estimate of a signed Ramanujan sum is needed. -/
namespace GoldbachLocal.High
open GoldbachLocal.Adaptive Finset MeasureTheory
open scoped Classical
noncomputable section

def spectralCap (n H : ℕ) (L T R : ℝ) (f : ℝ → ℂ) (U : Set ℝ) : Prop :=
  ∀ a : ℝ, 30 ≤ a → a ≤ R → ∀ S : Set ℝ, MeasurableSet S → S ⊆ U →
    S ⊆ retain a (radius n L a) → windowInput S f H (localBound n L T a)

def price (n L T : ℝ) := 10^14 * n * T^4/L^2

lemma price_small {n L T : ℝ} (hn : 0 < n) (hl : 0 < L) (ht : 1 ≤ T) :
    localBound n L T 30 + massBound n L T 30 ≤ price n L T / 60 := by
  have hp := zero_lt_one.trans_le ht
  unfold localBound massBound price
  field_simp
  linarith only [ht]

lemma price_large {n L T q : ℝ} (hn : 0 < n) (hl : 0 < L) (ht : 0 < T) (hq : 0 < q) :
    localBound n L T (q/2) ≤ price n L T / q := by
  unfold localBound price
  field_simp
  norm_num

theorem center_bound {n H : ℕ} {L T R : ℝ} (hn : 0 < (n:ℝ)) (hL : 4^15 ≤ L)
    (ht : 1 ≤ T) (hlog : Real.log L = T) (hR : 60 ≤ R)
    (hτ : radius n L R < 1/(4*(H:ℝ)))
    {f : ℝ → ℂ} (hf : Continuous f) {U : Set ℝ}
    (hU : MeasurableSet U) (hu : U ⊆ Set.Ioc (0:ℝ) (1/4))
    (hcap : ∀ t ∈ U, ‖f t‖ ≤ height n L T)
    (hwin : spectralCap n H L T R f U)
    (i : Label) (hi : i ∈ grid ⌊R⌋₊) :
    ‖centers U (radius n L R) f n i‖ ≤ price n L T / (i.1:ℝ) := by
  let τ := radius n L R
  let S := piece U τ i
  have hS : MeasurableSet S := piece_meas hU τ i
  have hs : S ⊆ U := fun _ h => h.1.1
  obtain ⟨hq,hqr,_⟩ := in_grid hi
  have hq0 : (0:ℝ) < i.1 := by exact_mod_cast hq
  have hqR : (i.1:ℝ) ≤ R := (Nat.cast_le.mpr hqr).trans (Nat.floor_le (by linarith only [hR]))
  have hd (t) (h : t ∈ S) : |t-(i.2:ℝ)/i.1| ≤ τ := tent_distance hq h.1.2
  have hl : 0 < L := by linarith only [hL]
  have ht' : 0 < T := by linarith only [ht]
  refine (four_paid hf hS n).trans ?_
  by_cases h60 : (60:ℝ) ≤ i.1
  · let a := (i.1:ℝ)/2
    have ha : 30 ≤ a := by unfold a; linarith only [h60]
    have har : a ≤ R := by unfold a; linarith only [hqR,hR]
    have hlow : a ≤ ((i.1-1:ℕ):ℝ) := by
      unfold a
      rw [Nat.cast_sub hq,Nat.cast_one]
      linarith only [h60]
    have hsub : S ⊆ retain a (radius n L a) :=
      piece_retains hlow (by unfold τ radius; gcongr)
    exact (mass_from_interval (hs.trans hu) hτ hd (hwin a ha har S hS hs hsub)).trans
      (price_large hn hl ht' hq0)
  · let V := retain 30 (radius n L 30)
    have hV : MeasurableSet V := retain_meas _ _
    have hm : localMass (S ∩ V) f ≤ localBound n L T 30 := by
      have hp : S ∩ V ⊆ U := Set.inter_subset_left.trans hs
      exact mass_from_interval (hp.trans hu) hτ (fun t h => hd t h.1)
        (hwin 30 le_rfl (by linarith only [hR]) _ (hS.inter hV) hp Set.inter_subset_right)
    have hr3 : 30 ≤ L^3 :=
      le_trans (by norm_num : (30:ℝ) ≤ (4^15)^3) (pow_le_pow_left₀ (by norm_num) hL 3)
    have ha : unitVol.real (S \ V) ≤ 16*radius n L 30*T :=
      removed_area (by norm_num) (by unfold radius; positivity) ht hlog hr3 S
    have hb : localMass (S \ V) f ≤ massBound n L T 30 := by
      refine (restricted_energy (hS.diff hV) (fun t hx => hcap t (hs hx.1))).trans ?_
      exact (mul_le_mul_of_nonneg_right ha (sq_nonneg _)).trans
        (mass_bound hn hl ht' (by norm_num))
    have he : localMass S f = localMass (S ∩ V) f + localMass (S \ V) f := by
      rw [mass_on hS,mass_on (hS.inter hV),mass_on (hS.diff hV)]
      exact (integral_inter_add_sdiff hV (integrable_unit (hf.norm.pow 2)).integrableOn).symm
    rw [he]
    exact ((add_le_add hm hb).trans (price_small hn hl ht)).trans
      (div_le_div_of_nonneg_left (by unfold price; positivity) hq0 (not_le.mp h60).le)

end
end GoldbachLocal.High
end

-- HighScales
section
namespace GoldbachLocal.High
open Finset Real Filter

def Subpower : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    (n.divisors.card:ℝ) ≤ C * (n:ℝ)^ε

theorem log_room (a b d : ℝ) (hd : 0 < d) :
    ∀ᶠ x : ℝ in atTop, a * (log x)^b ≤ x^d := by
  filter_upwards [((isLittleO_log_rpow_rpow_atTop b hd).const_mul_left a).eventuallyLE,
    Filter.eventually_ge_atTop (0 : ℝ)] with x hx hx0
  exact (le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0 d)] using hx)

theorem divisor_room (hD : Subpower) (b s : ℕ) (hb : 0 < b) (hs : 0 < s) :
    ∀ᶠ L : ℝ in atTop, ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ L^b → (d.divisors.card:ℝ)^s ≤ L := by
  let ε := 1/(2*(b:ℝ)*(s:ℝ))
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨C,hC,h⟩ := hD ε hε
  filter_upwards [eventually_ge_atTop ((C^s)^2)] with L hL
  have hl : 0 < L := lt_of_lt_of_le (by positivity) hL
  intro d hd hdb
  have hc : C^s ≤ Real.sqrt L := (Real.le_sqrt (by positivity) hl.le).mpr hL
  have h₁ : ((d:ℝ)^ε)^s ≤ Real.sqrt L := by
    calc
      _ ≤ ((L^b)^ε)^s :=
        pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by positivity) hdb hε.le) s
      _ = _ := by
        rw [← Real.rpow_natCast L b,← Real.rpow_mul hl.le,← Real.rpow_mul_natCast hl.le,
          show (b:ℝ)*ε*(s:ℝ) = 1/2 by unfold ε; field_simp,Real.sqrt_eq_rpow]
  refine (pow_le_pow_left₀ (by positivity) (h d hd) s).trans ?_
  rw [mul_pow]
  exact (mul_le_mul hc h₁ (by positivity) (by positivity)).trans_eq (Real.mul_self_sqrt hl.le)

theorem freq_count (k : ℕ) {L : ℝ} (hl : 1 ≤ L) :
    ((⌊L^k⌋₊ ^ (k*2):ℕ):ℝ) ≤ L^(k*(k*2)) := by
  rw [Nat.cast_pow, pow_mul L k (k*2)]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) _

theorem batch_arithmetic (hD : Subpower) (k : ℕ) (hk : 2 ≤ k) :
    ∀ᶠ L : ℝ in atTop,
      4^15 ≤ L ∧ 10^18*(log L)^4 ≤ L ∧ 60 ≤ L^k ∧
      (∀ d ∈ Icc 1 (⌊L^k⌋₊^(k*2)), (d.divisors.card:ℝ)^(k*2) ≤ L) ∧
      1 + log ((⌊L^k⌋₊^(k*2):ℕ):ℝ) ≤ L := by
  let b := k*(k*2)
  have hk0 : 0 < k := by omega
  have hb : 0 < b := by unfold b; positivity
  filter_upwards [eventually_ge_atTop (4^15:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    log_room (10^18) (4:ℕ) 1 zero_lt_one, log_room (1+b) 1 1 zero_lt_one,
    divisor_room hD b (k*2) hb (by omega)] with L hL ht hc hm hd
  have hl : 1 ≤ L := by linarith only [hL]
  have hp : 0 < L := zero_lt_one.trans_le hl
  have hq : 60 ≤ L^k := le_trans (by linarith only [hL] : (60:ℝ) ≤ L)
    (le_self_pow₀ hl hk0.ne')
  refine ⟨hL,by simpa only [Real.rpow_natCast,Real.rpow_one] using hc,hq,?_,?_⟩
  · intro d hmem
    exact hd d (mem_Icc.mp hmem).1 ((Nat.cast_le.mpr (mem_Icc.mp hmem).2).trans (freq_count k hl))
  · have hf : 1 ≤ ⌊L^k⌋₊ := (Nat.one_le_floor_iff _).mpr (by linarith only [hq])
    have hq0 : (0:ℝ) < (⌊L^k⌋₊^(k*2):ℕ) := by
      exact_mod_cast (Nat.pow_pos (show 0 < ⌊L^k⌋₊ from hf) : 0 < ⌊L^k⌋₊^(k*2))
    have hlog := Real.log_le_log hq0 (freq_count k hl)
    rw [Real.log_pow] at hlog
    simp only [Real.rpow_one] at hm
    change (1+((k*(k*2):ℕ):ℝ))*log L ≤ L at hm
    linarith only [hlog,ht,hm]

theorem fit_shifts (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ W, W ≤ n.sqrt →
      200000*((2*W:ℕ):ℝ)*(Real.log n)^k*(Real.log n)^3 ≤ n := by
  have tn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [tn.eventually (log_room 400000 ((k+3:ℕ):ℝ) (1/2) (by norm_num)),
    (Real.tendsto_log_atTop.comp tn).eventually_ge_atTop 1] with n h ht
  intro W hw
  have h1 : 1 ≤ log (n:ℝ) := ht
  have hl : 400000*log (n:ℝ)^(k+3) ≤ Real.sqrt n := by
    rw [Real.sqrt_eq_rpow]
    simpa only [Real.rpow_natCast] using h
  have hs : (W:ℝ) ≤ Real.sqrt n :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast Nat.le_sqrt'.mp hw)
  calc
    _ = (W:ℝ)*(400000*log (n:ℝ)^(k+3)) := by push_cast; ring
    _ ≤ Real.sqrt n * Real.sqrt n := mul_le_mul hs hl (by positivity) (by positivity)
    _ = (n:ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)

theorem wide_scales (k : ℕ) (B c d : ℝ) (hB : 0 < B) (hc : 0 < c)
    (hd : 0 < d) (hd1 : d ≤ 1) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ W : ℕ, admissible d n W →
      let H := 2*W
      let X := n + H
      let L := Real.log (n : ℝ)
      let T := Real.log L
      let Q := ⌊Real.log X ^ B⌋₊
      1 ≤ H ∧ X ≤ 2*n ∧ (H:ℝ) ≤ (n:ℝ)/L^8 ∧ (X:ℝ)^d ≤ H ∧
      1 ≤ Q ∧ 100*(Q:ℝ)^2 ≤ H ∧ 100*(Q:ℝ)^3 ≤ X ∧ 1 ≤ L ∧ 10 + 4*B ≤ T ∧ 4^15 ≤ L ∧
      L^(k+2) ≤ H ∧
      c * X * Real.log (X:ℝ)^(-((k+4:ℕ):ℝ)) ≤ (n:ℝ)/L^(k+2) := by
  have tn : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have tl := Real.tendsto_log_atTop.comp tn
  have tt := Real.tendsto_log_atTop.comp tl
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp
    ((tn.eventually (log_room 100 (B * ↑(2:ℕ)) d hd)).and
     (tn.eventually (log_room 100 (B * ↑(3:ℕ)) 1 zero_lt_one)))
  filter_upwards [Filter.eventually_ge_atTop M, Filter.eventually_ge_atTop (4:ℕ),
    tl.eventually_ge_atTop 1, tl.eventually_ge_atTop (2*c), tt.eventually_ge_atTop (10 + 4*B),
    tl.eventually_ge_atTop (4^15),
    tn.eventually (log_room 1 ((k+2:ℕ):ℝ) d hd)]
    with n hnM hn hL hLc hT hbig h3
  rintro W ⟨hw,hw8⟩ H X L T Q
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hw0 : 0 < W := Nat.cast_pos.mp ((Real.rpow_pos_of_pos hn0 d).trans_le hw)
  have hHX : H ≤ n := by
    have ht8 : 1 ≤ L^8 := one_le_pow₀ hL
    exact Nat.cast_le.mp (hw8.trans (div_le_self hn0.le ht8))
  have hX : X ≤ 2*n := by unfold X; omega
  have hnx : n ≤ X := Nat.le_add_right _ _
  have hx0 : (0:ℝ) < X := hn0.trans_le (Nat.cast_le.mpr hnx)
  have hx2 : (X:ℝ) ≤ 2*n := by exact_mod_cast hX
  have hpower : (X:ℝ)^d ≤ H := by
    calc
      _ ≤ (2 * (n:ℝ))^d := Real.rpow_le_rpow hx0.le hx2 hd.le
      _ = (2:ℝ)^d * (n:ℝ)^d := Real.mul_rpow (by norm_num) hn0.le
      _ ≤ (2:ℝ)^1 * (W:ℝ) := by
        rw [pow_one]
        have h2 : (2:ℝ)^d ≤ 2 := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hd1
        exact mul_le_mul h2 hw (by positivity) (by norm_num)
      _ = (H:ℝ) := by simp [H]
  have hlow : (n:ℝ)^d ≤ H := hw.trans (by exact_mod_cast (show W ≤ H by unfold H; omega))
  have hD : L ≤ Real.log X := Real.log_le_log hn0 (Nat.cast_le.mpr hnx)
  have hD1 : 1 ≤ Real.log X := le_trans hL hD
  have hD0 : 0 ≤ Real.log X := zero_le_one.trans hD1
  have hQ : (Q:ℝ) ≤ Real.log X ^ B := Nat.floor_le (Real.rpow_nonneg hD0 B)
  obtain ⟨hQ2, hQ3⟩ := hM X (hnM.trans hnx)
  refine ⟨by unfold H; omega, hX, hw8, hpower, ?_, ?_, ?_, hL, hT, hbig, ?_, ?_⟩
  · exact (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow hD1 hB.le)
  · refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ 2)
      (by norm_num : (0:ℝ) ≤ 100)).trans (le_trans ?_ hpower)
    rw [← Real.rpow_mul_natCast hD0]
    exact hQ2
  · refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ 3)
      (by norm_num : (0:ℝ) ≤ 100)).trans ?_
    rw [← Real.rpow_mul_natCast hD0]
    simpa only [Real.rpow_one] using hQ3
  · exact le_trans (by simpa only [one_mul, Real.rpow_natCast] using h3) hlow
  · have h2c : 2*c ≤ L^2 := by
      have h1L : 1 ≤ L := hL
      exact le_trans (show 2*c ≤ L from hLc) (by nlinarith only [h1L])
    rw [Real.rpow_neg hD0, Real.rpow_natCast, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ c * (2*n) * L^(k+2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx2 hc.le) (by positivity)
      _ = (n:ℝ) * (2*c * L^(k+2)) := by ring
      _ ≤ (n:ℝ) * (L^2 * L^(k+2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2c (by positivity)) hn0.le
      _ = (n:ℝ) * L^(k+4) := by ring
      _ ≤ _ := by gcongr


end GoldbachLocal.High
end

-- HighBounds
section
namespace GoldbachLocal.High
open GoldbachLocal.Adaptive Finset MeasureTheory Real Filter
open scoped Classical
noncomputable section

/-- The support of the mask includes either sign of the normalized
    quarter-arc coefficient. -/
def rare (D : ℕ → ℝ) (n W : ℕ) :=
  (range W).filter fun j => ((n+2*j:ℕ):ℝ) ≤ 128*|D (n+2*j)|

lemma pay_large {n x y z : ℝ} (hx : n ≤ 128*x)
    (hy : x ≤ y + (n/512)) (hz : y ≤ z + (n/512)) : n/512 + n/512 ≤ z := by
  linarith only [hx,hy,hz]

lemma pay_split {n x y : ℝ} (hn : 0 < n) (hy : 0 ≤ y)
    (k : ℕ) (h : n/512 + n/512 ≤ x+y) :
    1 ≤ (512/n)^2*x^2 + (512/n)^(k*2)*y^(k*2) := by
  have ht (a : ℝ) (ha : n/512 ≤ a) : 1 ≤ 512/n*a := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hn]
    linarith only [ha]
  rcases le_total (n/512) x with he|he
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [← mul_pow]
    exact one_le_pow₀ (ht x he)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [← mul_pow]
    exact one_le_pow₀ (ht y (by linarith only [h,he]))

lemma even_subsum {n W : ℕ} (f : ℕ → ℝ) (hf : ∀ h, 0 ≤ f h)
    (s : Finset ℕ) (hs : s ⊆ range W) :
    (∑ j ∈ s, f (n+2*j)) ≤ ∑ m ∈ Icc n (n+2*W), f m := by
  refine sum_le_sum_of_injOn (fun j => n+2*j) ?_ ?_ (fun _ _ => le_rfl) (fun m _ _ => hf m)
  · intro i _ j _ h
    dsimp at h
    omega
  · intro m hm
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    have := mem_range.mp (hs hj)
    exact mem_Icc.mpr ⟨by omega,by omega⟩

lemma lag_subsum {W : ℕ} (f : ℕ → ℝ) (hf : ∀ h, 0 ≤ f h)
    (s : Finset ℕ) (hs : s ⊆ range W) :
    (∑ j ∈ s, f (2*j)) ≤ ∑ h ∈ range (2*W+1), f h := by
  refine sum_le_sum_of_injOn (fun j => 2*j) ?_ ?_ (fun _ _ => le_rfl) (fun m _ _ => hf m)
  · intro i _ j _ h
    dsimp at h
    omega
  · intro m hm
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    have := mem_range.mp (hs hj)
    exact mem_range.mpr (by omega)

theorem count_rare {n W k : ℕ} (hn : 0 < (n:ℝ)) (D : ℕ → ℝ)
    (F P : ℕ → ℂ)
    (h : ∀ j ∈ rare D n W, 1 ≤ (512/(n:ℝ))^2*‖F (n+2*j)‖^2 +
      (512/(n:ℝ))^(k*2)*‖P (2*j)‖^(k*2))
    {A B : ℝ} (hF : (∑ m ∈ Icc n (n+2*W), ‖F m‖^2) ≤ A)
    (hP : (∑ h ∈ range (2*W+1), ‖P h‖^(k*2)) ≤ B) :
    ((rare D n W).card:ℝ) ≤ (512/(n:ℝ))^2*A + (512/(n:ℝ))^(k*2)*B := by
  have he := (sum_le_sum h)
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,← mul_sum,← mul_sum] at he
  refine he.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  · exact (even_subsum (fun m => ‖F m‖^2) (fun _ => sq_nonneg _) _ (filter_subset _ _)).trans hF
  · exact (lag_subsum (fun m => ‖P m‖^(k*2)) (fun _ => by positivity) _ (filter_subset _ _)).trans hP

lemma high_cost {n H L T : ℝ} (k : ℕ) (hk : 2 ≤ k)
    (hn : 0 < n) (hh : 1 ≤ H) (hl : 1 ≤ L) (ht : 1 ≤ T) (hroom : 10^18*T^4 ≤ L) :
    (512/n)^2 * (8*H*localBound n L T (L^k)*(48*n*L)) +
      (512/n)^(k*2) * (8*(H+1)*price n L T^(k*2)*L^2) ≤ 17*H/L^k := by
  have hl' : 0 < L := zero_lt_one.trans_le hl
  have ht' : 0 < T := zero_lt_one.trans_le ht
  have hh' : 0 < H := zero_lt_one.trans_le hh
  have h₁ : (512/n)^2 * (8*H*localBound n L T (L^k)*(48*n*L)) ≤ H/L^k := by
    unfold localBound
    field_simp
    linarith only [hroom,show 0 ≤ T^4 by positivity]
  have hsmall : 512/n * price n L T ≤ 1/L := by
    unfold price
    field_simp
    linarith only [hroom,show 0 ≤ T^4 by positivity]
  have hfactor : (1/L)^(k*2)*L^2 ≤ 1/L^k := by
    rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
    exact pow_le_pow_right₀ hl (by omega)
  have h₂ : (512/n)^(k*2) * (8*(H+1)*price n L T^(k*2)*L^2) ≤ 16*H/L^k := by
    calc
      _ = 8*(H+1)*((512/n*price n L T)^(k*2)*L^2) := by ring
      _ ≤ 8*(H+1)*((1/L)^(k*2)*L^2) := by
        have hp : 0 ≤ price n L T := by unfold price; positivity
        gcongr
      _ ≤ 16*H*(1/L^k) :=
        mul_le_mul (by linarith only [hh]) hfactor (by positivity) (by positivity)
      _ = _ := by ring
  exact (add_le_add h₁ h₂).trans_eq (by ring)

lemma phase_room {n H L R : ℝ} (hn : 0 < n) (hh : 1 ≤ H) (hl : 1 ≤ L)
    (hr : 0 < R) (h : 200000*H*R*L^3 ≤ n) :
    radius n L R < 1/(4*H) ∧ radius n L R ≤ 1/4 ∧
    8*H*radius n L R*(48*n*L) ≤ n/512 := by
  have hl' := zero_lt_one.trans_le hl
  have hh' := zero_lt_one.trans_le hh
  have h1 : radius n L R < 1/(4*H) := by
    unfold radius
    field_simp
    have h3 : L^2 ≤ L^3 := pow_le_pow_right₀ hl (by decide)
    linarith only [h,mul_le_mul_of_nonneg_left h3 (show 0 ≤ H*R by positivity),
      show 0 < H*R*L^2 by positivity]
  refine ⟨h1,h1.le.trans (one_div_le_one_div_of_le (by norm_num) (by linarith)),?_⟩
  unfold radius
  field_simp
  linarith only [h,show 0 ≤ H*R*L^3 by positivity]

theorem rare_bound (n W k : ℕ) (L T : ℝ) (D : ℕ → ℝ)
    (hn : 0 < (n:ℝ)) (hw : 1 ≤ W) (hk : 2 ≤ k) (hL : 4^15 ≤ L)
    (ht : 1 ≤ T) (htL : log L = T) (hR : 60 ≤ L^k)
    (hroom : 10^18*T^4 ≤ L)
    (hshift : 200000*((2*W:ℕ):ℝ)*L^k*L^3 ≤ n)
    (hm : ⌊L^k⌋₊^(k*2) ≤ 2*(2*W+1))
    (hdiv : ∀ d ∈ Icc 1 (⌊L^k⌋₊^(k*2)), (d.divisors.card:ℝ)^(k*2) ≤ L)
    (hlog : 1+log ((⌊L^k⌋₊^(k*2):ℕ):ℝ) ≤ L)
    {f : ℝ → ℂ} (hf : Continuous f) (hp : Function.Periodic f 1)
    {U : Set ℝ} (hU : MeasurableSet U) (hu : U ⊆ Set.Ioc (0:ℝ) (1/4))
    (hcap : ∀ t ∈ U, ‖f t‖ ≤ height n L T)
    (hglobal : (∫ t, ‖f t‖^2 ∂unitVol) ≤ 48*n*L)
    (hwin : spectralCap n (2*W) L T (L^k) f U)
    (hd : ∀ m, n ≤ m → m ≤ n+2*W → |D m| ≤ ‖four U f m‖ + (n:ℝ)/512) :
    ((rare D n W).card:ℝ) ≤ 34*W/L^k := by
  let H := 2*W
  let R := L^k
  let τ := radius n L R
  let Q := ⌊R⌋₊
  let V := retain R τ
  let F := four (U ∩ V) f
  let P := coeff Q (centers U τ f n)
  have hH : 1 ≤ H := by unfold H; omega
  have hh : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hl : 1 ≤ L := by linarith only [hL]
  have hl0 : 0 < L := zero_lt_one.trans_le hl
  have ht0 : 0 < T := zero_lt_one.trans_le ht
  have hr : 0 < R := by unfold R; positivity
  have hu0 : 0 ≤ τ := by unfold τ radius; positivity
  obtain ⟨hτ,ht4,herr⟩ := phase_room hn hh hl hr hshift
  have hF : (∑ m ∈ Icc n (n+H), ‖F m‖^2) ≤
      8*(H:ℝ)*localBound n L T R*(48*n*L) := by
    have hS : MeasurableSet (U ∩ V) := hU.inter (retain_meas _ _)
    exact window_parseval (@KcOmegaVeryShortAsymptotic.ShortParseval.short_interval_parseval) hS (Set.inter_subset_left.trans hu) hf hp n H hH
      (by unfold localBound; positivity) (by positivity) (by rw [intervalIntegral.integral_of_le zero_le_one]; exact hglobal)
      (hwin R (by linarith only [hR]) le_rfl _ hS Set.inter_subset_left Set.inter_subset_right)
  have hP : (∑ h ∈ range (H+1), ‖P h‖^(k*2)) ≤
      8*((H:ℝ)+1)*price n L T^(k*2)*L^2 :=
    grid_moment Q H k _ _ _ (by unfold price; positivity) hl0.le hm hdiv hlog
      (center_bound hn hL ht htL hR hτ hf hU hu hcap hwin)
  have hpoint (j) (hj : j ∈ rare D n W) :
      1 ≤ (512/(n:ℝ))^2*‖F (n+2*j)‖^2 + (512/(n:ℝ))^(k*2)*‖P (2*j)‖^(k*2) := by
    obtain ⟨hjm,hbig⟩ := mem_filter.mp hj
    have hj' := mem_range.mp hjm
    have hjH : 2*j ≤ H := by unfold H; omega
    let m := n+2*j
    have hn' : (n:ℝ) ≤ (m:ℝ) := Nat.cast_le.mpr (Nat.le_add_right n _)
    have hh' : ‖four U f m - F m - P (2*j)‖ ≤ (n:ℝ)/512 :=
      (combined_variation hu hU hf n (2*j) H hjH R ht4 hu0).trans
        ((mul_le_mul_of_nonneg_left hglobal (by positivity)).trans herr)
    have hv : ‖four U f m‖ ≤ ‖F m‖ + ‖P (2*j)‖ + (n:ℝ)/512 := by
      have h₁ := norm_le_norm_sub_add (four U f m) (F m)
      have h₂ := norm_le_norm_sub_add (four U f m - F m) (P (2*j))
      linarith only [h₁,h₂,hh']
    have hx : (n:ℝ) ≤ 128*|D m| := hn'.trans hbig
    exact pay_split hn (norm_nonneg _) k
      (pay_large hx (hd m (Nat.le_add_right _ _) (by unfold m; omega)) hv)
  refine (count_rare hn D F P hpoint hF hP).trans ?_
  refine (high_cost k hk hn hh hl ht hroom).trans_eq ?_
  unfold H
  push_cast
  ring

end
end GoldbachLocal.High
end

-- HighTransfer
section
namespace GoldbachLocal.High
open Finset Filter Real MeasureTheory GoldbachLocal.Adaptive
noncomputable section

def DeepInput (d : ℝ) (k : ℕ) : Prop :=
  ∃ (B c : ℝ) (N : ℕ), 0 < B ∧ 0 < c ∧ ∀ X H : ℕ, N ≤ X → 4 ≤ X →
    (X:ℝ)^d ≤ H → H ≤ X →
    windowInput (dark X ⌊log X ^ B⌋₊) (primeSum X) H
      (c * X * log (X:ℝ) ^ (-((k+4:ℕ):ℝ)))

theorem endpoint_room {n L T : ℝ} (hn : 0 < n) (hl : 0 < L) (ht : 1 ≤ T)
    (hroom : 10^18*T^4 ≤ L) : 100000000000*n*T^2/L ≤ n/512 := by
  have h24 : T^2 ≤ T^4 := pow_le_pow_right₀ ht (by decide)
  field_simp
  linarith only [h24,hroom,sq_nonneg T]

theorem high_local_bound (k : ℕ) {n H X L T r : ℝ}
    (hn : 0 < n) (hL : 1 ≤ L) (hT : 1 ≤ T) (hr : 1 ≤ r) (hr3 : r ≤ L^k)
    (hh : L^(k+2) ≤ H) (hx : X ≤ 2*n) :
    3*(n/L^(k+2)) + 300*X/(2*H) + 50000000/(radius n L r/T^4)
      + 8*(height n L T)^2 * (radius n L r/T^4)/(r^2/T^4) ≤ localBound n L T r := by
  have hp : 0 < L := zero_lt_one.trans_le hL
  have ht : 0 < T := zero_lt_one.trans_le hT
  have ha : 0 < r := zero_lt_one.trans_le hr
  have ht4 : 1 ≤ T^4 := one_le_pow₀ hT
  let u := n*T^4/(L^2*r)
  have hu : 0 ≤ u := by unfold u; positivity
  have hA : n/L^(k+2) ≤ u := by
    apply div_le_div₀ (by positivity) (by simpa using mul_le_mul_of_nonneg_left ht4 hn.le)
      (by positivity)
    calc
      _ ≤ L^2 * L^k := by gcongr
      _ = _ := by ring
  have hB : 300*X/(2*H) ≤ 300*u := by
    calc
      _ ≤ 300*(2*n)/(2*L^(k+2)) := div_le_div₀ (by positivity) (by gcongr) (by positivity) (by gcongr)
      _ = 300*(n/L^(k+2)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hA (by norm_num)
  have hC : 50000000/(radius n L r/T^4) = 50000000*u := by
    unfold radius u
    field_simp
  have hD : 8*(height n L T)^2 * (radius n L r/T^4)/(r^2/T^4) ≤ 4608000000*u := by
    unfold height radius u
    calc
      _ = 4608000000*(n*T^2/(L^2*r)) := by field_simp; ring
      _ ≤ _ := by
        have ht24 : T^2 ≤ T^4 := pow_le_pow_right₀ hT (by decide)
        gcongr
  have he : localBound n L T r = 5000000000*u := by unfold localBound u; ring
  rw [he]
  linarith only [hA,hB,hC,hD,hu]

/-- A bound for every fixed moment order. The exceptional set is for
    the actual moving cutoff and includes both signs. -/
theorem exceptional_from_data {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (D : ℕ → ℝ) (hmove : GoldbachLocal.CutData D) (hg : geomRule)
    (hphi : ∀ q : ℕ, 1 ≤ q → (q:ℝ)/q.totient ≤ 1 + log q / log 2)
    (hT : ∀ X Q, MeasurableSet (dark X Q))
    (ha : WideInput) (hD : Subpower) (k : ℕ) (hk : 2 ≤ k) (hi : DeepInput d k) :
    ∀ᶠ n : ℕ in atTop, ∀ W, admissible d n W → W ≤ n.sqrt →
      ((rare D n W).card:ℝ) ≤ 34*W/(log (n:ℝ))^k := by
  obtain ⟨B,c,N,hB,hc,hi'⟩ := hi
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((ha B hB).and prDiff_bound)
  have tn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have tl := Real.tendsto_log_atTop.comp tn
  filter_upwards [hmove, wide_scales k B c d hB hc hd hd1, eventually_ge_atTop (N+K+40003),
    tl.eventually (batch_arithmetic hD k hk),fit_shifts k,
    tn.eventually (log_room 1 ((k*(k*2):ℕ):ℝ) d hd)]
    with n hmv hsc hn hbatch hfit hgrid
  intro W hW hsqrt
  let H := 2*W
  let X := n+H
  let L := log (n:ℝ)
  let T := log L
  let Q := ⌊log X ^ B⌋₊
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnX : n ≤ X := Nat.le_add_right _ _
  have hx : (0:ℝ) < X := hn0.trans_le (Nat.cast_le.mpr hnX)
  obtain ⟨hH,hX,hdist,hw,hQ,hsep,hsep',hL,htB,hbig,hh,hlast⟩ := hsc W hW
  have htB' : 10+4*B ≤ T := htB
  have ht : 1 ≤ T := by linarith only [htB',hB]
  have ht4 : 30 ≤ T^4 := by
    exact le_trans (by norm_num : (30:ℝ) ≤ 10^4)
      (pow_le_pow_left₀ (by norm_num) (show 10 ≤ T by linarith only [htB',hB]) 4)
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hd' : (X:ℝ)-n ≤ n/L^8 := by
    simpa only [X,Nat.cast_add,add_sub_cancel_left] using hdist
  obtain ⟨U,_,hU,hsU,_,_,_,hcap,hmod,hglobal,he⟩ := hmv X hnX hX hd'
  have hxlog : 1 ≤ log X := hL.trans (log_le_log hn0 (Nat.cast_le.mpr hnX))
  have hxlog' : 0 < log X := zero_lt_one.trans_le hxlog
  have hQ' : (Q:ℝ) ≤ log X ^ B := Nat.floor_le (by positivity)
  have hsq := uniform_ratio hn0 hnX hX hL hB htB hQ' hphi
  obtain ⟨hap,hpow⟩ := hK X (by omega)
  have hPP : windowInput (dark X Q) (primeSum X) H (n/L^(k+2)) := by
    intro u
    exact (hi' X H (by omega) (by omega) hw (Nat.le_add_left _ _) u).trans hlast
  have hz : Continuous (Z X) := by unfold Z wave; fun_prop
  have hwin : spectralCap n H L T (L^k) (Z X) U := by
    intro a ha2 ha3 S hS hs hsv
    have ha1 : 1 ≤ a := by linarith only [ha2]
    have hwid : 0 < radius n L a := by unfold radius; positivity
    have hf : freeArc S a (radius n L a) := fun t ht' => retain_clear _ _ t (hsv ht')
    have hloc := rescaled_energy hx hxlog hQ hQ' hH hsep hsep' ha2 hwid ht4 hS (hs.trans hsU) hf
      (fun t ht' => hcap t (hs ht')) hmod hpow hsq hg (hT X Q) hap hPP
    intro θ
    exact (hloc θ).trans (high_local_bound k hn0 hL ht ha1 ha3 hh (by exact_mod_cast hX))
  obtain ⟨_,hroom,hR,hdiv,hlog⟩ := hbatch
  have hW1 : 1 ≤ W := Nat.cast_pos.mp ((Real.rpow_pos_of_pos hn0 d).trans_le hW.1)
  have hmax : L^(k*(k*2)) ≤ (n:ℝ)^d := by
    simpa only [Real.rpow_natCast,one_mul] using hgrid
  have hQm : ⌊L^k⌋₊^(k*2) ≤ W :=
    Nat.cast_le.mp ((freq_count k hL).trans (hmax.trans hW.1))
  have hgrid' : ⌊L^k⌋₊^(k*2) ≤ 2*(2*W+1) := by omega
  refine rare_bound n W k L T D hn0 hW1 hk hbig ht rfl hR hroom (hfit W hsqrt) hgrid'
    hdiv hlog hz (Z_period X) hU hsU hcap hglobal hwin ?_
  intro m hnm hmx
  exact (he m hnm hmx).trans (add_le_add le_rfl (endpoint_room hn0 hl ht hroom))

end
end GoldbachLocal.High
end

-- SpikeBridge
section
namespace GoldbachSpikeStudy

open Finset
def eventuallyEven (P : ℕ → Prop) : Prop :=
  ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → P n

noncomputable def lossOf (D : ℕ → ℝ) (n : ℕ) : ℝ := max 0 (-D n / (n:ℝ))

noncomputable def pairMass (pr : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ x ∈ Icc 3 (m-3), pr x * pr (m-x)

noncomputable def primes (m : ℕ) : ℝ := if m.Prime then Real.log m else 0

noncomputable def ordered (m : ℕ) :=
  ((Icc 3 (m-3)).filter fun p => p.Prime ∧ (m-p).Prime).card

theorem to_pairs (m : ℕ) :
    pairMass primes m ≤ (ordered m : ℝ) * (Real.log (m:ℝ))^2 := by
  unfold pairMass ordered
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_le_sum fun x hx => ?_
  have hx' : x ≤ m := by have := (mem_Icc.mp hx).2; omega
  by_cases hp : x.Prime
  · by_cases hq : (m-x).Prime
    · simp only [primes, hp, hq, and_self, ↓reduceIte, sq]
      have l₁ := Real.log_nonneg (show (1:ℝ) ≤ (m-x:ℕ) by exact_mod_cast hq.one_le)
      have l₂ := Real.log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast hp.one_le.trans hx')
      exact mul_le_mul (Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hx'))
        (Real.log_le_log (by exact_mod_cast hq.pos) (by exact_mod_cast Nat.sub_le m x)) l₁ l₂
    · simp [primes, hq]
  · simp [primes, hp]

end GoldbachSpikeStudy
end

-- Actual
section
namespace GoldbachLocal
open Filter Finset Real MeasureTheory MovingArc TypeTwoDiagonal
noncomputable section

def D (m : ℕ) : ℝ := by
  classical
  let l (n : ℕ) := Real.log n
  let pr (x : ℕ) := if x.Prime then l x else 0
  let model (x : ℕ) : ℝ := if Nat.Coprime x 30 then 15/4 else 0
  let err (x : ℕ) := pr x - model x
  let wave (n : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℂ :=
    ∑ x ∈ Finset.Icc 3 (n-3), (f x:ℂ) * Complex.exp (2*Real.pi*Complex.I*x*t)
  let J (n : ℕ) (f g : ℕ → ℝ) (t : ℝ) :=
    (wave n f t * wave n g t * Complex.exp (-2*Real.pi*Complex.I*n*t)).re
  let r₀ (n : ℕ) : ℝ := 1/(6*(n:ℝ))
  let major (n : ℕ) (t : ℝ) := ∃ q ∈ Finset.Icc 1 (⌊l n ^ 2⌋₊), ∃ b ∈ Finset.range (q+1),
    |q*t - (b:ℝ)| ≤ l n ^ 2 / n
  let minor (n : ℕ) (t : ℝ) := @ite ℝ (major n t) (Classical.propDecidable _) 0 (J n err err t)
  let cutArc (n : ℕ) := ∫ t in r₀ n..(1/4:ℝ), minor n t
  exact cutArc m

/-- Keep the dependence of the wheel sum on the distance to its nearest pole. -/
theorem wheel_bound {X : ℕ} (h : MovingArc.Size X) : modelRule X := by
  intro t ht
  let a := round (30*t)
  have hr : |30*t-(a:ℝ)| ≤ 1/2 := abs_sub_round _
  have h1 : 0 ≤ (a:ℤ) := by
    have ha : (-1:ℝ) < a := by linarith only [(abs_le.mp hr).2,ht.1]
    have : (-1:ℤ) < a := by exact_mod_cast ha
    omega
  have h2 : a ≤ 30 := by
    have ha : (a:ℝ) < 31 := by linarith only [(abs_le.mp hr).1,ht.2]
    have : a < (31:ℤ) := by exact_mod_cast ha
    omega
  refine ⟨a.toNat,mem_range.mpr (by omega),?_⟩
  have he : (a.toNat:ℝ) = (a:ℝ) := by exact_mod_cast Int.toNat_of_nonneg h1
  rw [he,abs_of_nonneg (norm_nonneg _)]
  have hper (k : ℕ) : AtgWheel.model (30+k) = AtgWheel.model k := by
    simp only [AtgWheel.model,Nat.add_comm 30,Nat.coprime_add_self_left]
  have hh := MovingArc.periodic 3 (X-3) 30 (by have := h.big; omega)
    AtgWheel.model RestoreArc.model_abs hper t
  norm_num only [Nat.cast_ofNat] at hh
  unfold GoldbachLocal.wave
  simp_rw [RestoreArc.phase_eq]
  exact hh

/-- The pointwise cap, low-denominator exclusion, and change of endpoint
    all come with their original constants. -/
theorem actual_cut : CutData D := by
  unfold CutData
  filter_upwards [eventually_good] with n h
  intro X ha hb hd L T
  let U := openSet n X
  let V := fun r : ℝ => region ⌊r^6⌋₊ (width n L r)
  have hu : MeasurableSet U := region_meas _ _
  refine ⟨U,V,hu,fun _ hw => hw.1, fun _ => region_meas _ _, ?_, ?_,
    fun _ hw => cap_at h ha hb hw, wheel_bound (h.sizes X ha), Z_int h ha hb, ?_⟩
  · intro r hr
    have hsub : U \ V r ⊆ region 0 0 \ region ⌊r^6⌋₊ (width n L r) := by
      rintro t ⟨hu',hw⟩
      refine ⟨⟨hu'.1,?_⟩,hw⟩
      intro hbad
      obtain ⟨q,hq,_⟩ := mem_arcs.mp hbad
      obtain ⟨hq1,hq0⟩ := mem_Icc.mp hq
      omega
    have ht : 0 ≤ width n L r := by unfold width; positivity
    change TypeTwoDiagonal.unitMeasure.real (U \ V r) ≤ _
    refine (measureReal_mono hsub).trans
      ((lost_area (Nat.zero_le _) (u:=0) le_rfl ht).trans ?_)
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, sub_zero]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ r^6)) (by norm_num)) ht
  · intro r _ t ht q a hq hqr hle
    exact lt_of_not_ge fun hm => ht.2 (mem_arcs.mpr
      ⟨q,mem_Icc.mpr ⟨hq,Nat.le_floor hqr⟩,a,mem_range.mpr (by omega),hm⟩)
  · intro m hnm hmx
    have hm : (X:ℝ)-m ≤ n/RestoreArc.L n^8 :=
      (sub_le_sub_left (Nat.cast_le.mpr hnm : (n:ℝ) ≤ m) _).trans hd
    have hr := coef_round h hnm hmx hb hm
    have hd' : D m = (trueVal m).re := cut_re (h.sizes m hnm).toReady
    rw [hd']
    refine (Complex.abs_re_le_norm _).trans ?_
    have ht := norm_add_le (trueVal m - val n X m) (val n X m)
    rw [sub_add_cancel, add_comm] at ht
    exact ht.trans (add_le_add le_rfl hr)

end
end GoldbachLocal
end

-- Consequences
section
namespace GoldbachLocal
open GoldbachSpikeStudy
noncomputable def loss := lossOf D
end GoldbachLocal
end

-- Weighted
section
/- The expansion and model calculation are adapted from
   AtgQuarterWeightedTransfer.lean, lines 28–47 and 50–122, revision
   1b5567f69ed87a0a024d48b93b45e278238026ad. We retain the signed minor
   coefficient and the weighted number of ordered prime pairs. -/
namespace GoldbachLocal
open Finset Real Filter GoldbachSpikeStudy
open scoped Classical
noncomputable section

theorem signed_transfer :
    eventuallyEven fun n => (543/500:ℝ)*n + 4*D n ≤ pairMass primes n := by
  classical
  obtain ⟨N1, hN1_40, hN1⟩ := Conjectures.Goldbach.AtgQuarterMixedSaving (1 / 100000 : ℝ) (by norm_num)
  obtain ⟨N2, _, hN2⟩ := Conjectures.Goldbach.AtgOriginResidualSaving (1 / 100000 : ℝ) (by norm_num)
  obtain ⟨N3, _, hN3⟩ := Conjectures.Goldbach.AtgResidualMajor
  let N4 : ℕ := 2000000
  refine ⟨max (max N1 N2) (max N3 N4), hN1_40.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro n hn heven
  have hn1 : N1 ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn2 : N2 ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn3 : N3 ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn4 : N4 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn40 : 40003 ≤ n := hN1_40.trans hn1
  have hn_r : (2000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hfull_me : |∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.model AtgWheel.err t| ≤
      (1 / 100000 : ℝ) * (n : ℝ) :=
    hN1 n hn1 heven
  have horig_ee : |∫ t in (0 : ℝ)..AtgWheel.r₀ n, AtgWheel.J n AtgWheel.err AtgWheel.err t| ≤
      (1 / 100000 : ℝ) * (n : ℝ) :=
    hN2 n hn2 heven
  have hres_maj : -(8 / 100 : ℝ) * (n : ℝ) ≤ AtgWheel.arc n AtgWheel.err AtgWheel.err - D n :=
    hN3 n hn3 heven
  have hfull_mm : (45 / 128 : ℝ) * (n : ℝ) - 32 ≤
      ∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.model AtgWheel.model t := by
    have hcounts := (WT.counts n hn40 heven).2
    have hB : (n : ℝ) ≤ 10 * ((WT.B n).card : ℝ) + 90 := by
      exact_mod_cast (show n ≤ 10 * (WT.B n).card + 90 by omega)
    have hF_eq : (∫ t in (0 : ℝ)..(1 / 4 : ℝ), WT.F n t) =
        ∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.model AtgWheel.model t := by
      apply intervalIntegral.integral_congr
      intro t _
      let P (x : ℕ) (t : ℝ) := Complex.exp (2 * Real.pi * Complex.I * x * t)
      have hw : AtgWheel.wave n AtgWheel.model t = ∑ x ∈ WT.A n, (15 / 4 : ℂ) * P x t := by
        unfold AtgWheel.wave AtgWheel.model WT.A P
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro x _
        split_ifs <;> simp
      change WT.F n t = (AtgWheel.wave n AtgWheel.model t * AtgWheel.wave n AtgWheel.model t *
        Complex.exp (-2 * Real.pi * Complex.I * n * t)).re
      rw [hw, Finset.sum_mul_sum, Finset.sum_mul, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_mul, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro y _
      let u : ℝ := 2 * Real.pi * (x + (y : ℝ) - n) * t
      have eq : (15 / 4 : ℂ) * P x t * (15 / 4 * P y t) * Complex.exp (-2 * Real.pi * Complex.I * n * t) =
          ((225 / 16 : ℝ) : ℂ) * Complex.exp ((u : ℂ) * Complex.I) := by
        unfold P u
        rw [show ∀ a b c : ℂ, 15 / 4 * a * (15 / 4 * b) * c = 225 / 16 * (a * b * c) by intros; ring,
          ← Complex.exp_add, ← Complex.exp_add]
        push_cast
        congr 2
        ring
      rw [eq, Complex.re_ofReal_mul]
      simp [WT.K, Complex.exp_re, u]
    have hval := WT.full n heven
    rw [hF_eq] at hval
    rw [hval]
    linarith
  have hfull_split :
      (∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.pr AtgWheel.pr t) =
      (∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.model AtgWheel.model t) +
        2 * (∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.model AtgWheel.err t) +
        (∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.err AtgWheel.err t) := by
    have hw (t : ℝ) : AtgWheel.wave n AtgWheel.pr t =
        AtgWheel.wave n AtgWheel.model t + AtgWheel.wave n AtgWheel.err t := by
      unfold AtgWheel.wave AtgWheel.err
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by push_cast; ring
    have heq : AtgWheel.J n AtgWheel.pr AtgWheel.pr = fun t =>
        AtgWheel.J n AtgWheel.model AtgWheel.model t +
          2 * AtgWheel.J n AtgWheel.model AtgWheel.err t +
          AtgWheel.J n AtgWheel.err AtgWheel.err t := by
      ext t
      unfold AtgWheel.J
      rw [hw]
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
      ring
    have ha := (AtgWheel.cont n AtgWheel.model AtgWheel.model).intervalIntegrable (0 : ℝ) (1 / 4 : ℝ)
      (μ := MeasureTheory.volume)
    have hb := (show Continuous (fun t => 2 * AtgWheel.J n AtgWheel.model AtgWheel.err t) from
      continuous_const.mul (AtgWheel.cont n AtgWheel.model AtgWheel.err)).intervalIntegrable
      (0 : ℝ) (1 / 4 : ℝ) (μ := MeasureTheory.volume)
    have hc := (AtgWheel.cont n AtgWheel.err AtgWheel.err).intervalIntegrable (0 : ℝ) (1 / 4 : ℝ)
      (μ := MeasureTheory.volume)
    rw [heq, intervalIntegral.integral_add (ha.add hb) hc, intervalIntegral.integral_add ha hb,
      intervalIntegral.integral_const_mul]
  have hee_split :
      (∫ t in (0 : ℝ)..AtgWheel.r₀ n, AtgWheel.J n AtgWheel.err AtgWheel.err t) +
        AtgWheel.arc n AtgWheel.err AtgWheel.err =
      ∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.err AtgWheel.err t :=
    intervalIntegral.integral_add_adjacent_intervals
      ((AtgWheel.cont n AtgWheel.err AtgWheel.err).intervalIntegrable _ _)
      ((AtgWheel.cont n AtgWheel.err AtgWheel.err).intervalIntegrable _ _)
  have hodd : RestoreArc.oddSupport n AtgWheel.pr := by
    intro x hx hne
    have hp : x.Prime := by
      by_contra hp
      simp [AtgWheel.pr,hp] at hne
    have hx3 := (RestoreArc.W_bounds hx).1
    obtain ⟨j,hj⟩ := hp.odd_of_ne_two (by omega)
    omega
  have hdiag : (∫ t in (0:ℝ)..1/4, AtgWheel.J n AtgWheel.pr AtgWheel.pr t) =
      pairMass primes n * (1/4) :=
    RestoreArc.quarter_diag heven AtgWheel.pr hodd
  have hme_lo := (abs_le.mp hfull_me).1
  have horig_lo := (abs_le.mp horig_ee).1
  linarith only [hme_lo,horig_lo,hres_maj,hfull_mm,hfull_split,hee_split,hdiag,hn_r]

theorem transfer :
    eventuallyEven fun n => 543/500 * (n:ℝ) ≤ pairMass primes n + 4*n*loss n := by
  obtain ⟨N,hN,h⟩ := signed_transfer
  refine ⟨N,hN,?_⟩
  intro n hn he
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hv : -(D n)/(n:ℝ) ≤ loss n := le_max_right _ _
  linarith only [(div_le_iff₀ hp).mp hv,h n hn he]

end
end GoldbachLocal
end

-- LongRuns
section
namespace GoldbachLocal.High
open Filter Finset Real GoldbachSpikeStudy
open scoped Classical
noncomputable section

def CountRule (D : ℕ → ℝ) (d : ℝ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ᶠ n : ℕ in atTop,
    ∀ W : ℕ, (n:ℝ)^d ≤ W → W ≤ n.sqrt →
      ((rare D n W).card:ℝ) ≤ 34*W/(log n)^k

def abundant (m : ℕ) : Prop :=
  (21/20:ℝ)*m ≤ (ordered m:ℝ) * (log (m:ℝ))^2

def Comparison (D : ℕ → ℝ) : Prop :=
  eventuallyEven fun n => 543/500 * (n:ℝ) ≤ pairMass primes n + 4*n*lossOf D n

theorem short_admissible (d : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ W : ℕ, (n:ℝ)^d ≤ W → W ≤ n.sqrt → admissible d n W := by
  filter_upwards [sqrt_window 0 (by norm_num)] with n h
  intro W hw hw'
  exact ⟨hw,le_trans (Nat.cast_le.mpr (Nat.mul_le_mul_left 2 hw')) h.2⟩

theorem from_count_rule {D : ℕ → ℝ} {d : ℝ} (h : CountRule D d) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ W : ℕ, (n:ℝ)^d ≤ W → W ≤ n.sqrt →
      8*((rare D n W).card:ℝ)*(log n)^k < (W:ℝ) := by
  have tn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [h (k+2) (by omega), (Real.tendsto_log_atTop.comp tn).eventually_ge_atTop 20,
    eventually_ge_atTop (1:ℕ)] with n hx hl hn
  intro W hw hW
  have h1 : 20 ≤ log (n:ℝ) := hl
  have hL : 0 < log n := by linarith only [h1]
  have hp : 0 < (W:ℝ) := (Real.rpow_pos_of_pos (by exact_mod_cast hn) d).trans_le hw
  have ha := (le_div_iff₀ (by positivity)).mp (hx W hw hW)
  rw [pow_add] at ha
  have ht : (272:ℝ) < (log n)^2 := by nlinarith only [h1]
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (Real.log (n:ℝ)))
  linarith only [ha,mul_lt_mul_of_pos_left ht hp]

theorem off_rare {D : ℕ → ℝ} {n W j : ℕ} (hn : 0 < n)
    (hj : j < W) (he : j ∉ rare D n W) :
    lossOf D (n+2*j) < 1/128 := by
  let m := n+2*j
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by unfold m; omega)
  have hv : 128*|D m| < (m:ℝ) := lt_of_not_ge fun h =>
    he (mem_filter.mpr ⟨mem_range.mpr hj,h⟩)
  exact max_lt (by norm_num)
    ((div_lt_iff₀ hp).mpr (by linarith only [hv,neg_le_abs (D m)]))

end
end GoldbachLocal.High
end

-- FocusQuantitative
section
namespace GoldbachLocal.High
open Filter Real Finset GoldbachSpikeStudy
open scoped Classical
noncomputable section

def fixedLeft (n j : ℕ) :=
  (Icc 3 (n/2)).filter fun x => x.Prime ∧ (n+2*j-x).Prime

def plentiful (n j : ℕ) : Prop :=
  (n:ℝ) ≤ 2*((fixedLeft n j).card:ℝ)*(log n)^2

def badStarts (n W : ℕ) :=
  (Ico 1 W).filter fun j => ¬ plentiful n j

theorem fold_ordered (n j : ℕ) :
    ordered (n+2*j) ≤ 2*((fixedLeft n j).card+j) := by
  let m := n+2*j
  let all := (Icc 3 (m-3)).filter fun x => x.Prime ∧ (m-x).Prime
  let T := fixedLeft n j ∪ Ioc (n/2) (m/2)
  have ht : T.card ≤ (fixedLeft n j).card + j := by
    refine (card_union_le _ _).trans ?_
    rw [Nat.card_Ioc]
    unfold m
    omega
  have half (x : ℕ) (hx : x ∈ all) (hu : x ≤ m/2) : x ∈ T := by
    obtain ⟨hr,hp,hq⟩ := mem_filter.mp hx
    by_cases h : x ≤ n/2
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hr).1,h⟩,hp,hq⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨not_le.mp h,hu⟩)
  have sub : all ⊆ T ∪ T.image (fun x => m-x) := by
    intro x hx
    by_cases h : x ≤ m/2
    · exact mem_union_left _ (half x hx h)
    · obtain ⟨hr,hp,hq⟩ := mem_filter.mp hx
      obtain ⟨hl,hu⟩ := mem_Icc.mp hr
      have he : m-(m-x) = x := by omega
      have hy : m-x ∈ all := mem_filter.mpr
        ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hq,by rw [he]; exact hp⟩
      exact mem_union_right _ (mem_image.mpr ⟨m-x,half _ hy (by omega),he⟩)
  exact ((card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add ht
    (card_image_le.trans ht)))).trans_eq (two_mul _).symm

theorem half_room :
    ∀ᶠ n : ℕ in atTop, ∀ j < n.sqrt, abundant (n+2*j) → plentiful n j := by
  have tn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (4:ℕ), (Real.tendsto_log_atTop.comp tn).eventually_ge_atTop 100,
    tn.eventually (log_room 1000 (2:ℕ) (1/2) (by norm_num))] with n hn hl hh
  intro j hj ha
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h100 : 100 ≤ log n := hl
  have hL : 0 < log n := by linarith only [h100]
  have hslack : 1000*(n.sqrt:ℝ)*(log n)^2 ≤ (n:ℝ) := by
    have h₂ : 1000*(log n)^2 ≤ Real.sqrt n := by
      rw [Real.sqrt_eq_rpow]
      simpa only [Real.rpow_natCast] using hh
    have hs : (n.sqrt:ℝ) ≤ Real.sqrt n :=
      (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast Nat.sqrt_le' n)
    calc
      _ = (n.sqrt:ℝ)*(1000*(log n)^2) := by ring
      _ ≤ Real.sqrt n * Real.sqrt n := mul_le_mul hs h₂ (by positivity) (by positivity)
      _ = (n:ℝ) := Real.mul_self_sqrt hn0.le
  let m := n+2*j
  have hnm : n ≤ m := Nat.le_add_right _ _
  have hn' : (n:ℝ) ≤ (m:ℝ) := Nat.cast_le.mpr hnm
  have hm2 : m ≤ 2*n := by
    have hj' := (Nat.le_sqrt'.mp hj.le)
    unfold m
    nlinarith
  have hlm : 0 ≤ log m := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  have hlog : log m ≤ (101/100) * log n := by
    have he := Real.log_le_log (hn0.trans_le hn') (show (m:ℝ) ≤ 2*n by exact_mod_cast hm2)
    rw [Real.log_mul (by norm_num) hn0.ne'] at he
    linarith only [he,h100,Real.log_two_lt_d9]
  have hb : (ordered m:ℝ) ≤ 2*(((fixedLeft n j).card:ℝ)+(n.sqrt:ℝ)) := by
    exact_mod_cast (fold_ordered n j).trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_left hj.le _))
  have hc : (21/20:ℝ)*m ≤ 2*(((fixedLeft n j).card:ℝ)+(n.sqrt:ℝ))*((101/100)*log n)^2 :=
    ha.trans (mul_le_mul hb (pow_le_pow_left₀ hlm hlog 2) (sq_nonneg _) (by positivity))
  unfold plentiful
  linarith only [hc,hslack,hn',hn0]

theorem fixed_inclusion {D : ℕ → ℝ} (hc : Comparison D) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ W ≤ n.sqrt, badStarts n W ⊆ rare D n W := by
  obtain ⟨N,hN,hn⟩ := hc
  filter_upwards [half_room,eventually_ge_atTop N] with n hg hn'
  intro he W hw j hj
  obtain ⟨hij,hbad⟩ := mem_filter.mp hj
  have ht := (mem_Ico.mp hij).2
  by_contra hno
  have hv := off_rare (D:=D) (show 0 < n by omega) ht hno
  have hb := hn _ (hn'.trans (Nat.le_add_right n (2*j))) (he.add (even_two_mul j))
  have hp : 0 < ((n+2*j:ℕ):ℝ) := by exact_mod_cast (show 0 < n+2*j by omega)
  apply hbad
  apply hg j (ht.trans_le hw)
  unfold abundant
  exact le_trans (by linarith only [hp,hb,mul_lt_mul_of_pos_left hv hp]) (to_pairs _)

theorem uniform_fixed {D : ℕ → ℝ} {d : ℝ} (h : CountRule D d)
    (hc : Comparison D) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ W : ℕ, (n:ℝ)^d ≤ W → W ≤ n.sqrt →
      8*((badStarts n W).card:ℝ)*(log n)^k < (W:ℝ) := by
  filter_upwards [fixed_inclusion hc,from_count_rule h k,eventually_ge_atTop (2:ℕ)] with n hi hb hn
  intro he W hw hW
  have hl : 0 < log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  apply lt_of_le_of_lt _ (hb W hw hW)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card (hi he W hW))) (by norm_num)) (by positivity)

end
end GoldbachLocal.High
end

-- HighActual
section
namespace GoldbachLocal.High
open Finset Filter Real GoldbachSpikeStudy
open scoped Classical
noncomputable section

/-- The logarithmic exponent is arbitrary and fixed before the starting
    point is chosen. No effective starting point is asserted here. -/
theorem exception_count (δ : ℝ) (hδ : 0 < δ) (hδ' : (1:ℝ)/3+δ ≤ 1)
    (k : ℕ) (hk : 2 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ W, admissible ((1:ℝ)/3+δ) n W → W ≤ n.sqrt →
      ((rare D n W).card:ℝ) ≤ 34*W/(log (n:ℝ))^k :=
  exceptional_from_data (by linarith only [hδ]) hδ' D actual_cut
    (fun X _ hp hh => KcOmegaVeryShortAsymptotic.ShortParseval.norm_sum_Ioc_ee_le 0 X hp hh)
    (fun q hq => Conjectures.Goldbach.DeepThreeQuartersFromFareyError_aux.totient_ratio_le q hq)
    (fun X Q => KcOmegaVeryShortAsymptotic.MinorArcs.measurableSet_minorArcs X Q Q)
    (fun B hB => PerelliPintzMajor.grh_approx B (2*B) hB)
    Conjectures.Goldbach.DivisorCountSubpower k hk
    (PerelliPintzFinal.local_input LFunction_eq_zero_re ((k+4:ℕ):ℝ) δ (by positivity) hδ)

theorem all_counts {d : ℝ} (hd : 1/3 < d) (hd' : d ≤ 1) : CountRule D d := by
  intro k hk
  have hδ : 0 < d - 1/3 := sub_pos.mpr hd
  have he : (1:ℝ)/3+(d-1/3) = d := by ring
  have ha := exception_count (d-1/3) hδ (by rw [he]; exact hd') k hk
  rw [he] at ha
  filter_upwards [ha,short_admissible d] with n h1 h2
  exact fun W hw hW => h1 W (h2 W hw hW) hW

theorem actual_comparison : Comparison D := GoldbachLocal.transfer

theorem all_fixed_windows {d : ℝ} (hd : 1/3 < d) (hd' : d < 1/2) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ W : ℕ, (n:ℝ)^d ≤ W → W ≤ n.sqrt →
      8*((badStarts n W).card:ℝ)*(log n)^k < (W:ℝ) :=
  uniform_fixed (all_counts hd (by linarith only [hd'])) actual_comparison k

/-- The order of the quantifiers is important: first fix k, then choose N. -/
theorem stronger_F01 (k : ℕ) :
    eventuallyEven fun n => 8*((badStarts n n.sqrt).card:ℝ)*(log n)^k < (n.sqrt:ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((all_fixed_windows (d:=(5:ℝ)/12) (by norm_num) (by norm_num) k).and
      (sqrt_window ((5:ℝ)/12) (by norm_num)))
  refine ⟨max N 40003,le_max_right _ _,?_⟩
  intro n hn he
  obtain ⟨ha,hb⟩ := hN n ((le_max_left _ _).trans hn)
  exact ha he _ hb.1 le_rfl

def originalLeftPoor (n : ℕ) := (Ico 1 n.sqrt).filter fun j =>
  ¬ ((n:ℝ) ≤ 1000*((fixedLeft n j).card:ℝ)*(log n)^2)

theorem comparison_original : eventuallyEven fun n =>
    ((originalLeftPoor n).card:ℝ)*log n ≤ 16*(n.sqrt:ℝ) := by
  obtain ⟨N,hN,h⟩ := stronger_F01 1
  refine ⟨N,hN,?_⟩
  intro n hn he
  have hl : 0 < log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hsub : originalLeftPoor n ⊆ badStarts n n.sqrt := by
    intro j hj
    obtain ⟨hx,hno⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨hx,fun hyes => hno ?_⟩
    exact (show (n:ℝ) ≤ 2*((fixedLeft n j).card:ℝ)*(log n)^2 from hyes).trans
      (by gcongr; norm_num)
  have hc := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hsub)) hl.le
  have ht : 8*((badStarts n n.sqrt).card:ℝ)*log n < (n.sqrt:ℝ) := by
    simpa only [pow_one] using h n hn he
  linarith only [hc,ht,Nat.cast_nonneg (α:=ℝ) n.sqrt]

end
end GoldbachLocal.High
end

theorem Conjectures.Goldbach.FocusShortPoorCount : (by
  classical
  let Ev (P : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → P n
  let H (n : ℕ) := Nat.sqrt n
  let l (n : ℕ) := Real.log n
  let S (n : ℕ) := (Finset.Icc 3 (n-3)).filter fun x => x.Prime ∧ (n-x).Prime
  let W (n : ℕ) := Finset.Ico 1 (H n)
  let A (n j : ℕ) := (Finset.Icc 3 (n/2)).filter fun x => x.Prime ∧ (n+2*j-x).Prime
  let rich (n j : ℕ) := (n:ℝ) ≤ 1000 * ((A n j).card:ℝ) * l n ^ 2
  exact Ev fun n => (((W n).filter fun j => ¬ rich n j).card:ℝ) * l n ≤ 16 * (H n:ℝ)) := by
  exact GoldbachLocal.High.comparison_original
