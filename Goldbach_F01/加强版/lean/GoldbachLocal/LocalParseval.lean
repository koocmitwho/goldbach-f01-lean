import Mathlib
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.ShortParseval

-- SPDX-License-Identifier: Apache-2.0
/- GoldbachLocal. Adapted from goldbach-proofs at
   1b5567f69ed87a0a024d48b93b45e278238026ad. See LICENSE and SOURCES.md.
   This file generalizes the second factor of ShortParseval.lean (802–1069)
   to bounded measurable periodic functions. It applies the result with
   a periodic indicator, keeping the energy only on the selected layer.
   The quarter-period conversion adapts AtgShortLossLogSaving.lean. -/

namespace GoldbachLocal
open KcOmegaVeryShortAsymptotic.ShortParseval KcOmegaVeryShortAsymptotic.Basic
open scoped BigOperators Classical
section
open Finset Real Complex MeasureTheory Set

set_option maxHeartbeats 1600000 in
theorem bounded_short_parseval {S : Set ℝ} (hSm : MeasurableSet S)
    (hSp : ∀ x : ℝ, x ∈ S ↔ x + 1 ∈ S)
    {F G : ℝ → ℂ} (hFc : Continuous F) (hFp : Function.Periodic F 1)
    (hGc : Measurable G) (hGp : Function.Periodic G 1)
    (hGb : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, ‖G t‖ ≤ B)
    (a H : ℕ) (hH : 1 ≤ H) {MF : ℝ} (_hMF0 : 0 ≤ MF)
    (hMF : ∀ θ : ℝ, ∫ β in (θ - 1 / (4 * (H : ℝ)))..(θ + 1 / (4 * (H : ℝ))),
        (if β ∈ S then ‖F β‖ ^ 2 else 0) ≤ MF) :
    ∑ N ∈ Finset.Icc a (a + H),
        ‖∫ β in (0 : ℝ)..1, if β ∈ S then F β * G β * ee (-(N : ℝ) * β) else 0‖ ^ 2 ≤
      (Real.pi ^ 2 / 2) * (H : ℝ) * MF * ∫ θ in (0 : ℝ)..1, ‖G θ‖ ^ 2 := by
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  let δ : ℝ := 1 / (4 * (H : ℝ))
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  let c : ℤ := (a : ℤ) + ((H / 2 : ℕ) : ℤ)
  let h : ℝ → ℂ := fun β => if β ∈ S then F β * G β else 0
  have h_per : Function.Periodic h 1 := by
    intro β
    dsimp [h]
    have hmem : β + 1 ∈ S ↔ β ∈ S := (hSp β).symm
    rw [hmem, hFp β, hGp β]
  have h_meas : Measurable h :=
    Measurable.ite hSm (hFc.measurable.mul hGc) measurable_const
  obtain ⟨BF, hBF0, hBF⟩ := bounded_of_continuous_periodic hFc hFp
  obtain ⟨BG, hBG0, hBG⟩ := hGb
  have hGi (θ : ℝ) : IntervalIntegrable (fun u => ‖G (θ+u)‖ ^ 2) volume (-δ) δ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    refine Integrable.mono' (g := fun _ : ℝ => BG ^ 2) (integrableOn_const (by simp)) ?_ ?_
    · exact ((hGc.comp (measurable_const.add measurable_id)).norm.pow_const 2).aestronglyMeasurable
    · filter_upwards with u
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hBG _) 2
  have hh_bd : ∀ β : ℝ, ‖h β‖ ≤ BF * BG := by
    intro β; dsimp [h]; split_ifs
    · rw [norm_mul]; exact mul_le_mul (hBF β) (hBG β) (norm_nonneg _) hBF0
    · rw [norm_zero]; exact mul_nonneg hBF0 hBG0
  let Hc : ℝ → ℂ := fun θ => ∫ u in (-δ)..δ, ee (-(c : ℝ) * u) * h (θ + u)
  -- Measurability & boundedness of Hc
  have hHc_bd : ∀ θ : ℝ, ‖Hc θ‖ ≤ (2 * δ) * (BF * BG) := by
    intro θ
    dsimp [Hc]
    calc ‖∫ u in (-δ)..δ, ee (-(c : ℝ) * u) * h (θ + u)‖
        ≤ ∫ u in (-δ)..δ, ‖ee (-(c : ℝ) * u) * h (θ + u)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ _u in (-δ)..δ, (BF * BG) := by
          refine intervalIntegral.integral_mono_on (by linarith) ?_ intervalIntegrable_const ?_
          · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
            refine Integrable.mono' (g := fun _ : ℝ => BF * BG) (integrableOn_const (by simp)) ?_ ?_
            · exact (((continuous_ee_mul _).measurable.mul
                (h_meas.comp (measurable_const.add measurable_id))).norm).aestronglyMeasurable
            · filter_upwards with u
              rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul, norm_ee, one_mul]
              exact hh_bd (θ + u)
          · intro u _; rw [norm_mul, norm_ee, one_mul]; exact hh_bd (θ + u)
      _ = (2 * δ) * (BF * BG) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hHc_meas : AEStronglyMeasurable Hc (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    have heq : Hc = fun θ => ∫ u in Set.Ioc (-δ) δ, ee (-(c : ℝ) * u) * h (θ + u) := by
      ext θ; exact intervalIntegral.integral_of_le (by linarith)
    rw [heq]
    have hprod_meas : Measurable (fun p : ℝ × ℝ => ee (-(c : ℝ) * p.2) * h (p.1 + p.2)) :=
      ((continuous_ee_mul _).measurable.comp measurable_snd).mul
        (h_meas.comp (measurable_fst.add measurable_snd))
    exact hprod_meas.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  -- Fourier coefficient of Hc at N equals (∫_{-δ}^δ ee ((N - c) * u) du) * r(N)
  have hfourier : ∀ N : ℕ,
      ∫ θ in (0 : ℝ)..1, Hc θ * ee (-((N : ℤ) : ℝ) * θ) =
        (∫ u in (-δ)..δ, ee ((((N : ℤ) - c : ℤ) : ℝ) * u)) *
          (∫ β in (0 : ℝ)..1, if β ∈ S then F β * G β * ee (-(N : ℝ) * β) else 0) := by
    intro N
    have h1 : ∫ θ in (0 : ℝ)..1, Hc θ * ee (-((N : ℤ) : ℝ) * θ) =
        ∫ θ in Set.Ioc (0 : ℝ) 1, ∫ u in Set.Ioc (-δ) δ,
          ee (-(c : ℝ) * u) * h (θ + u) * ee (-(N : ℝ) * θ) := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
      dsimp [Hc]
      rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_mul_const]
      simp only [Int.cast_natCast]
    rw [h1]
    have hint_prod : Integrable (Function.uncurry fun θ u : ℝ =>
        ee (-(c : ℝ) * u) * h (θ + u) * ee (-(N : ℝ) * θ))
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (-δ) δ))) := by
      refine Integrable.mono' (g := fun _ => BF * BG) (integrable_const (BF * BG)) ?_ ?_
      · exact ((((continuous_ee_mul _).measurable.comp measurable_snd).mul
          (h_meas.comp (measurable_fst.add measurable_snd))).mul
          ((continuous_ee_mul _).measurable.comp measurable_fst)).aestronglyMeasurable
      · filter_upwards with p
        dsimp [Function.uncurry]
        rw [norm_mul, norm_mul, norm_ee, norm_ee, one_mul, mul_one]
        exact hh_bd (p.1 + p.2)
    rw [MeasureTheory.integral_integral_swap hint_prod]
    have hinner : ∀ u : ℝ,
        ∫ θ in Set.Ioc (0 : ℝ) 1, ee (-(c : ℝ) * u) * h (θ + u) * ee (-(N : ℝ) * θ) =
          ee ((((N : ℤ) - c : ℤ) : ℝ) * u) *
            ∫ β in (0 : ℝ)..1, if β ∈ S then F β * G β * ee (-(N : ℝ) * β) else 0 := by
      intro u
      rw [← intervalIntegral.integral_of_le (by norm_num)]
      have hrew : ∀ θ : ℝ, ee (-(c : ℝ) * u) * h (θ + u) * ee (-(N : ℝ) * θ) =
          ee ((((N : ℤ) - c : ℤ) : ℝ) * u) * (h (θ + u) * ee (-(N : ℝ) * (θ + u))) := by
        intro θ
        have hexp : ee (-(c : ℝ) * u) * ee (-(N : ℝ) * θ) =
            ee ((((N : ℤ) - c : ℤ) : ℝ) * u) * ee (-(N : ℝ) * (θ + u)) := by
          rw [← ee_add, ← ee_add]
          congr 1; push_cast; ring
        calc ee (-(c : ℝ) * u) * h (θ + u) * ee (-(N : ℝ) * θ)
            = (ee (-(c : ℝ) * u) * ee (-(N : ℝ) * θ)) * h (θ + u) := by ring
          _ = (ee ((((N : ℤ) - c : ℤ) : ℝ) * u) * ee (-(N : ℝ) * (θ + u))) * h (θ + u) := by rw [hexp]
          _ = _ := by ring
      rw [intervalIntegral.integral_congr fun θ _ => hrew θ, intervalIntegral.integral_const_mul]
      refine congrArg (ee ((((N : ℤ) - c : ℤ) : ℝ) * u) * ·) ?_
      have hper2 : Function.Periodic (fun β : ℝ => h β * ee (-(N : ℝ) * β)) 1 := by
        intro β
        dsimp only
        rw [h_per β, show -(N : ℝ) * (β + 1) = -(N : ℝ) * β + ((-(N : ℤ) : ℤ) : ℝ) by push_cast; ring,
            ee_add_int]
      have hshift : ∫ θ in (0 : ℝ)..1, h (θ + u) * ee (-(N : ℝ) * (θ + u)) =
          ∫ β in u..(u + 1), h β * ee (-(N : ℝ) * β) := by
        simpa [zero_add, add_comm] using
          intervalIntegral.integral_comp_add_right (fun β => h β * ee (-(N : ℝ) * β)) u (a := 0) (b := 1)
      rw [hshift, hper2.intervalIntegral_add_eq u 0, zero_add]
      refine intervalIntegral.integral_congr fun β _ => ?_
      dsimp [h]; split_ifs <;> simp
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u _ => hinner u]
    rw [MeasureTheory.integral_mul_const, ← intervalIntegral.integral_of_le (by linarith)]
  -- Apply finite Bessel inequality on I = (Icc a (a + H)).image Int.ofNat
  let Iint : Finset ℤ := (Finset.Icc a (a + H)).image (fun N : ℕ => (N : ℤ))
  have hbessel := finite_bessel_ineq hHc_meas hHc_bd Iint
  have hsum_ge : ((4 / Real.pi) * δ) ^ 2 *
      ∑ N ∈ Finset.Icc a (a + H),
        ‖∫ β in (0 : ℝ)..1, if β ∈ S then F β * G β * ee (-(N : ℝ) * β) else 0‖ ^ 2 ≤
      ∑ n ∈ Iint, ‖∫ θ in (0 : ℝ)..1, Hc θ * ee (-((n : ℝ) * θ))‖ ^ 2 := by
    dsimp [Iint]
    rw [Finset.sum_image (g := fun N : ℕ => (N : ℤ)) (fun x _ y _ h => Nat.cast_injective h), Finset.mul_sum]
    refine Finset.sum_le_sum fun N hN => ?_
    have hNI := Finset.mem_Icc.mp hN
    have hrew : (∫ θ in (0 : ℝ)..1, Hc θ * ee (-(((N : ℤ) : ℝ) * θ))) =
        ∫ θ in (0 : ℝ)..1, Hc θ * ee (-((N : ℤ) : ℝ) * θ) := by
      refine intervalIntegral.integral_congr fun θ _ => ?_; congr 2; ring
    rw [hrew, hfourier N, norm_mul, mul_pow]
    have hdiff_le : |(((N : ℤ) - c : ℤ) : ℝ)| ≤ 1 / (4 * δ) := by
      have h4d : 1 / (4 * δ) = (H : ℝ) := by dsimp [δ]; field_simp
      rw [h4d]
      have habs : |(N : ℤ) - c| ≤ (H : ℤ) := by
        dsimp [c]; rw [abs_le]; constructor <;> omega
      exact_mod_cast habs
    have hj := norm_integral_ee_symm_ge hδpos hdiff_le
    have hsq := pow_le_pow_left₀ (by positivity) hj 2
    rw [mul_pow] at hsq
    rw [mul_pow (‖∫ u in (-δ)..δ, ee ((((N : ℤ) - c : ℤ) : ℝ) * u)‖)]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  -- Bound ‖Hc θ‖^2 via Cauchy-Schwarz on (-δ)..δ
  have hHc_sq : ∀ θ : ℝ, ‖Hc θ‖ ^ 2 ≤ MF * ∫ u in (-δ)..δ, ‖G (θ + u)‖ ^ 2 := by
    intro θ
    let f1 : ℝ → ℝ := fun u => if θ + u ∈ S then ‖F (θ + u)‖ else 0
    let g1 : ℝ → ℝ := fun u => ‖G (θ + u)‖
    have hnorm : ‖Hc θ‖ ≤ ∫ u in (-δ)..δ, f1 u * g1 u := by
      dsimp [Hc]
      calc ‖∫ u in (-δ)..δ, ee (-(c : ℝ) * u) * h (θ + u)‖
          ≤ ∫ u in (-δ)..δ, ‖ee (-(c : ℝ) * u) * h (θ + u)‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ = ∫ u in (-δ)..δ, f1 u * g1 u := by
            refine intervalIntegral.integral_congr fun u _ => ?_
            rw [norm_mul, norm_ee, one_mul]
            dsimp [h, f1, g1]; split_ifs <;> simp
    have hnn_int : 0 ≤ ∫ u in (-δ)..δ, f1 u * g1 u :=
      intervalIntegral.integral_nonneg (by linarith) (fun u _ => by dsimp [f1, g1]; split_ifs <;> positivity)
    have hf2_int : IntervalIntegrable (fun u => f1 u ^ 2) volume (-δ) δ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      refine Integrable.mono' (g := fun _ => BF ^ 2) (integrableOn_const (by simp)) ?_ ?_
      · have hSm' : MeasurableSet {u : ℝ | θ + u ∈ S} := hSm.preimage (measurable_const.add measurable_id)
        exact ((Measurable.ite hSm' ((hFc.comp (continuous_const.add continuous_id)).norm.measurable)
          measurable_const).pow_const 2).aestronglyMeasurable
      · filter_upwards with u
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        dsimp [f1]; split_ifs
        · exact pow_le_pow_left₀ (norm_nonneg _) (hBF _) 2
        · simp; positivity
    have hg2_int : IntervalIntegrable (fun u => g1 u ^ 2) volume (-δ) δ :=
      hGi θ
    have hfg_int : IntervalIntegrable (fun u => f1 u * g1 u) volume (-δ) δ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      refine Integrable.mono' (g := fun _ => BF * BG) (integrableOn_const (by simp)) ?_ ?_
      · have hSm' : MeasurableSet {u : ℝ | θ + u ∈ S} := hSm.preimage (measurable_const.add measurable_id)
        exact ((Measurable.ite hSm' ((hFc.comp (continuous_const.add continuous_id)).norm.measurable)
          measurable_const).mul (hGc.comp (measurable_const.add measurable_id)).norm).aestronglyMeasurable
      · filter_upwards with u
        rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [f1, g1]; split_ifs <;> positivity)]
        dsimp [f1, g1]; split_ifs
        · exact mul_le_mul (hBF _) (hBG _) (norm_nonneg _) hBF0
        · simp; exact mul_nonneg hBF0 hBG0
    have hcs := intervalIntegral_mul_sq_le (by linarith) hf2_int hg2_int hfg_int
    have hf2_eq : ∫ u in (-δ)..δ, f1 u ^ 2 =
        ∫ β in (θ - δ)..(θ + δ), if β ∈ S then ‖F β‖ ^ 2 else 0 := by
      have hcongr : ∫ u in (-δ)..δ, f1 u ^ 2 =
          ∫ u in (-δ)..δ, (fun β => if β ∈ S then ‖F β‖ ^ 2 else 0) (θ + u) :=
        intervalIntegral.integral_congr fun u _ => by dsimp [f1]; split_ifs <;> simp
      rw [hcongr]
      simpa [sub_eq_add_neg] using
        intervalIntegral.integral_comp_add_left (fun β => if β ∈ S then ‖F β‖ ^ 2 else 0) θ (a := -δ) (b := δ)
    have hf2_le : ∫ u in (-δ)..δ, f1 u ^ 2 ≤ MF := by
      rw [hf2_eq]; exact hMF θ
    have hg2_nn : 0 ≤ ∫ u in (-δ)..δ, g1 u ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) (fun u _ => sq_nonneg _)
    calc ‖Hc θ‖ ^ 2 ≤ (∫ u in (-δ)..δ, f1 u * g1 u) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ (∫ u in (-δ)..δ, f1 u ^ 2) * (∫ u in (-δ)..δ, g1 u ^ 2) := hcs
      _ ≤ MF * ∫ u in (-δ)..δ, ‖G (θ + u)‖ ^ 2 := mul_le_mul_of_nonneg_right hf2_le hg2_nn
  -- Integrate hHc_sq over θ ∈ [0, 1] and swap integrals on G
  have hG_fubini : ∫ θ in (0 : ℝ)..1, (∫ u in (-δ)..δ, ‖G (θ + u)‖ ^ 2) =
      (2 * δ) * ∫ θ in (0 : ℝ)..1, ‖G θ‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    have hrew : ∀ θ : ℝ, ∫ u in (-δ)..δ, ‖G (θ + u)‖ ^ 2 = ∫ u in Set.Ioc (-δ) δ, ‖G (θ + u)‖ ^ 2 :=
      fun θ => intervalIntegral.integral_of_le (by linarith)
    simp_rw [hrew]
    have hintG : Integrable (Function.uncurry fun θ u : ℝ => ‖G (θ + u)‖ ^ 2)
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (-δ) δ))) := by
      refine Integrable.mono' (g := fun _ => BG ^ 2) (integrable_const (BG ^ 2)) ?_ ?_
      · exact ((hGc.comp (measurable_fst.add measurable_snd)).norm.pow_const 2).aestronglyMeasurable
      · filter_upwards with p
        dsimp [Function.uncurry]
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hBG _) 2
    rw [MeasureTheory.integral_integral_swap hintG]
    have hinnerG : ∀ u : ℝ, ∫ θ in Set.Ioc (0 : ℝ) 1, ‖G (θ + u)‖ ^ 2 = ∫ θ in (0 : ℝ)..1, ‖G θ‖ ^ 2 := by
      intro u
      rw [← intervalIntegral.integral_of_le (by norm_num)]
      have hperG : Function.Periodic (fun β : ℝ => ‖G β‖ ^ 2) 1 := fun β => by simp [hGp β]
      have hsh : ∫ θ in (0 : ℝ)..1, ‖G (θ + u)‖ ^ 2 = ∫ β in u..(u + 1), ‖G β‖ ^ 2 := by
        simpa [zero_add, add_comm] using
          intervalIntegral.integral_comp_add_right (fun β => ‖G β‖ ^ 2) u (a := 0) (b := 1)
      rw [hsh, hperG.intervalIntegral_add_eq u 0, zero_add]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u _ => hinnerG u]
    rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hHc_int : ∫ θ in (0 : ℝ)..1, ‖Hc θ‖ ^ 2 ≤ MF * ((2 * δ) * ∫ θ in (0 : ℝ)..1, ‖G θ‖ ^ 2) := by
    have h1 : IntervalIntegrable (fun θ => ‖Hc θ‖ ^ 2) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      refine Integrable.mono' (g := fun _ => ((2 * δ) * (BF * BG)) ^ 2) (integrableOn_const (by simp))
        (hHc_meas.norm.pow 2) ?_
      filter_upwards with θ
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hHc_bd θ) 2
    have h2 : IntervalIntegrable (fun θ => MF * ∫ u in (-δ)..δ, ‖G (θ + u)‖ ^ 2) volume 0 1 := by
      refine IntervalIntegrable.const_mul ?_ MF
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      refine Integrable.mono' (g := fun _ => (2 * δ) * BG ^ 2) (integrableOn_const (by simp)) ?_ ?_
      · have heq : (fun θ => ∫ u in (-δ)..δ, ‖G (θ + u)‖ ^ 2) =
            fun θ => ∫ u in Set.Ioc (-δ) δ, ‖G (θ + u)‖ ^ 2 := by
          ext θ; exact intervalIntegral.integral_of_le (by linarith)
        rw [heq]
        exact ((hGc.comp (measurable_fst.add measurable_snd)).norm.pow_const 2).stronglyMeasurable.integral_prod_right.aestronglyMeasurable
      · filter_upwards with θ
        rw [Real.norm_eq_abs, abs_of_nonneg (intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _))]
        calc ∫ u in (-δ)..δ, ‖G (θ + u)‖ ^ 2
            ≤ ∫ _u in (-δ)..δ, BG ^ 2 :=
              intervalIntegral.integral_mono_on (by linarith)
                (hGi θ)
                intervalIntegrable_const
                (fun u _ => pow_le_pow_left₀ (norm_nonneg _) (hBG _) 2)
          _ = (2 * δ) * BG ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    calc ∫ θ in (0 : ℝ)..1, ‖Hc θ‖ ^ 2
        ≤ ∫ θ in (0 : ℝ)..1, MF * ∫ u in (-δ)..δ, ‖G (θ + u)‖ ^ 2 :=
          intervalIntegral.integral_mono_on (by norm_num) h1 h2 (fun θ _ => hHc_sq θ)
      _ = MF * ∫ θ in (0 : ℝ)..1, ∫ u in (-δ)..δ, ‖G (θ + u)‖ ^ 2 := intervalIntegral.integral_const_mul _ _
      _ = MF * ((2 * δ) * ∫ θ in (0 : ℝ)..1, ‖G θ‖ ^ 2) := by rw [hG_fubini]
  have hcomb : ((4 / Real.pi) * δ) ^ 2 *
      ∑ N ∈ Finset.Icc a (a + H),
        ‖∫ β in (0 : ℝ)..1, if β ∈ S then F β * G β * ee (-(N : ℝ) * β) else 0‖ ^ 2 ≤
      MF * ((2 * δ) * ∫ θ in (0 : ℝ)..1, ‖G θ‖ ^ 2) :=
    hsum_ge.trans (hbessel.trans hHc_int)
  have hc_pos : 0 < ((4 / Real.pi) * δ) ^ 2 := by positivity
  have hdiv := (le_div_iff₀' hc_pos).mpr hcomb
  refine hdiv.trans_eq ?_
  dsimp [δ]
  field_simp [Real.pi_ne_zero, hHpos.ne']
  ring

end
end GoldbachLocal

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
namespace GoldbachLocal
open MeasureTheory KcOmegaVeryShortAsymptotic.ShortParseval KcOmegaVeryShortAsymptotic.Basic
open scoped Classical

noncomputable def four (S : Set ℝ) (Z : ℝ → ℂ) (m : ℕ) :=
  ∫ t, S.indicator (fun u => Z u ^ 2 * Complex.exp
    (((2 * Real.pi * (-(m:ℝ)*u):ℝ):ℂ)*Complex.I)) t ∂(volume.restrict (Set.Ioc (0:ℝ) 1))

theorem window_on_layer {S : Set ℝ} (hS : MeasurableSet S)
    (hs : S ⊆ Set.Ioc (0:ℝ) (1/4)) {Z : ℝ → ℂ} (hz : Continuous Z)
    (hp : Function.Periodic Z 1) (n H : ℕ) (hh : 1 ≤ H) {M A : ℝ}
    (hm : 0 ≤ M) (ha : 0 ≤ A) (he : (∫ t, S.indicator (fun u => ‖Z u‖^2) t ∂(volume.restrict (Set.Ioc (0:ℝ) 1))) ≤ A)
    (h : ∀ θ : ℝ, (∫ t in (θ-1/(4*(H:ℝ)))..(θ+1/(4*(H:ℝ))),
      if t ∈ S then ‖Z t‖^2 else 0) ≤ M) :
    (∑ m ∈ Finset.Icc n (n+H), ‖four S Z m‖^2) ≤ 8*(H:ℝ)*M*A := by
  have hhR : 1 ≤ (H:ℝ) := by exact_mod_cast hh
  have hd : 0 < 1 / (4 * (H : ℝ)) := by positivity
  have hd' : 1 / (4 * (H : ℝ)) ≤ 1/4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨U, hU, hu, hmemb, hw⟩ := periodize hS hs hz hp hd hd' hm h
  let G : ℝ → ℂ := U.indicator Z
  have hGm : Measurable G := hz.measurable.indicator hU
  have hGp : Function.Periodic G 1 := by
    intro t
    simp only [G, Set.indicator, ← hu t, hp t]
  have hGb : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, ‖G t‖ ≤ B := by
    obtain ⟨B,hB,hb⟩ := bounded_of_continuous_periodic hz hp
    refine ⟨B,hB,?_⟩
    intro t
    by_cases ht : t ∈ U
    · simpa [G, ht] using hb t
    · simpa [G, ht] using hB
  have hGA : (∫ t in (0:ℝ)..1, ‖G t‖^2) ≤ A := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine le_trans (le_of_eq ?_) he
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    by_cases hts : t ∈ S <;> simp [G, Set.indicator, hmemb t ht, hts]
  have hcoef (m : ℕ) : four S Z m =
      ∫ t in (0 : ℝ)..1, if t ∈ U then Z t * G t * ee (-(m:ℝ)*t) else 0 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    unfold four
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have hc : (((2 * Real.pi * (-(m:ℝ)*t):ℝ):ℂ)*Complex.I) =
        2 * (Real.pi:ℂ) * Complex.I * ((-(m:ℝ)*t:ℝ):ℂ) := by
      push_cast
      ring
    simp only [G, Set.indicator, hmemb t ht, pow_two, ee, hc]
    split <;> rfl
  have hπ : Real.pi^2 / 2 ≤ 8 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  simp_rw [hcoef]
  refine (bounded_short_parseval hU hu hz hp hGm hGp hGb n H hh hm hw).trans ?_
  exact (mul_le_mul_of_nonneg_left hGA (by positivity : 0 ≤ Real.pi ^ 2 / 2 * (H:ℝ) * M)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hπ (Nat.cast_nonneg H)) hm) ha)

end GoldbachLocal
