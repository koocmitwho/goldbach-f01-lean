import GoldbachLocal.AdaptiveTransfer
import GoldbachLocal.AdaptiveArea
import GoldbachLocal.Actual

-- SPDX-License-Identifier: Apache-2.0
/- A smaller error on short windows. Adapted from the coefficient
   splitting argument in AtgMovingMinorVariance.lean, sections on
   actual_area and coef_round. Denominator jumps are kept explicitly. -/
namespace GoldbachLocal.Adaptive
open Real Filter Finset MeasureTheory MovingArc TypeTwoDiagonal RestoreArc
noncomputable section

theorem boundary_area {n m X : ℕ} (h : MovingArc.Size n)
    (ha : n ≤ m) (hb : m ≤ X) (hc : X ≤ 2*n) (h2 : 2 ≤ L n)
    (hd : (X:ℝ) - n ≤ n/L n^8) :
    unitMeasure.real (openSet n X \ actual m) ≤ 40 * L n^2/n := by
  have hn := h.posR
  have hl := h.lpos
  have hn' : (n:ℝ) ≤ m := Nat.cast_le.mpr ha
  have hm : (m:ℝ) ≤ X := Nat.cast_le.mpr hb
  have hx : (X:ℝ)-m ≤ n/L n^8 := (sub_le_sub_left hn' _).trans hd
  have hlog : L m^2 - L n^2 ≤ 1 := log_square_step hn hn' hm h2 hd
  obtain ⟨hq,_,hu,_⟩ := new_bounds h ha (hb.trans hc)
  have he : (Q m:ℝ) - Q n ≤ 2 := by
    have ht : L n^2 < (Q n:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [qle m,ht,hlog]
  have hmain : (L m^2 - L n^2)/m ≤ 1/(n:ℝ) :=
    div_le_div₀ zero_le_one hlog hn hn'
  have hsame : L n^2/m - L n^2/X ≤ 1/(n:ℝ) := by
    refine (same_rad h ha hb).trans ?_
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx (sq_nonneg _)) (sq_nonneg _)).trans ?_
    field_simp
    exact one_le_pow₀ (by linarith only [h2])
  have ha2 : rad m - L n^2/X ≤ 2/(n:ℝ) := by
    rw [rad,show L m^2/m - L n^2/X = (L m^2-L n^2)/m + (L n^2/m-L n^2/X) by ring]
    rw [show (2:ℝ)/n = 1/(n:ℝ)+1/(n:ℝ) by ring]
    exact add_le_add hmain hsame
  have hv := actual_rad h ha (hb.trans hc) hb
  refine (lost_area hq (by positivity) hv).trans ?_
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (qle n) (by norm_num : (0:ℝ) ≤ 4))
    ha2 (sub_nonneg.mpr hv) (by positivity)
  have h2' := mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4))
    hu (rad_nonneg m) (by positivity)
  exact (add_le_add h1 h2').trans_eq (by ring)

theorem change_coeff {n m X : ℕ} (h : Good n)
    (ha : n ≤ m) (hb : m ≤ X) (hc : X ≤ 2*n) (h2 : 2 ≤ L n)
    (hd : (X:ℝ) - n ≤ n/L n^8) :
    ‖trueVal m-val n X m‖ ≤ 100000000000*n*R n^2/L n^2 := by
  have hsub := actual_sub h.toSize ha (hb.trans hc) hb
  have hua : MeasurableSet (actual m) := region_meas _ _
  have hub : MeasurableSet (openSet n X) := region_meas _ _
  rw [norm_sub_rev,trueVal,MovingArc.val,coef_split hua hub hsub (contP X) (contP m)]
  have hs := coef_const (f:=P X) (hub.diff hua) (sq_nonneg (MovingArc.cap n))
    (fun t ht => P_le h (ha.trans hb) hc ht.1) m
  have ht := hs.trans (mul_le_mul_of_nonneg_right (boundary_area h.toSize ha hb hc h2 hd)
    (sq_nonneg _))
  have hx : (X:ℝ)-m ≤ n/L n^8 := (sub_le_sub_left (Nat.cast_le.mpr ha : (n:ℝ) ≤ m) _).trans hd
  exact (norm_add_le _ _).trans ((add_le_add ht (coef_change h ha hb hc hx)).trans
    (change_cost h.posR h.lpos h.loglog))

theorem accurate_cut : CutData D := by
  unfold CutData
  filter_upwards [eventually_good] with n h
  intro X ha hb hd L T
  let U := openSet n X
  let V := fun r : ℝ => retain r (radius n L r)
  have hu : MeasurableSet U := region_meas _ _
  have h2 : 2 ≤ L := by
    change 2 ≤ RestoreArc.L n
    linarith only [h.more]
  refine ⟨U,V,hu,fun _ hw => hw.1, fun _ => retain_meas _ _, ?_,
    fun _ _ => retain_clear _ _, fun _ hw => cap_at h ha hb hw,
    GoldbachLocal.wheel_bound (h.sizes X ha),Z_int h ha hb,?_⟩
  · intro r hr hr3
    exact removed_area hr (by unfold radius; positivity) h.loglog rfl hr3 U
  · intro m hnm hmx
    have hr := change_coeff h hnm hmx hb h2 hd
    have hd' : D m = (trueVal m).re := cut_re (h.sizes m hnm).toReady
    rw [hd']
    refine (Complex.abs_re_le_norm _).trans ?_
    have ht := norm_add_le (trueVal m-val n X m) (val n X m)
    rw [sub_add_cancel,add_comm] at ht
    exact ht.trans (add_le_add le_rfl hr)

/-- Closed input from the pinned Dirichlet GRH development. -/
theorem endpoint (δ : ℝ) (hδ : 0 < δ) (hδ' : (1:ℝ)/3 + δ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ W, admissible ((1:ℝ)/3+δ) n W →
      (∑ j ∈ range W, (|D (n+2*j)|/((n+2*j:ℕ):ℝ))^2) ≤ (W:ℝ)*saving n :=
  short_from_data (by linarith only [hδ]) hδ' D accurate_cut
    (fun X _ hp hh => KcOmegaVeryShortAsymptotic.ShortParseval.norm_sum_Ioc_ee_le 0 X hp hh)
    (fun q hq => Conjectures.Goldbach.DeepThreeQuartersFromFareyError_aux.totient_ratio_le q hq)
    (fun X Q => KcOmegaVeryShortAsymptotic.MinorArcs.measurableSet_minorArcs X Q Q)
    (fun B hB => PerelliPintzMajor.grh_approx B (2*B) hB)
    (PerelliPintzFinal.local_input LFunction_eq_zero_re 7 δ (by norm_num) hδ)

theorem power_window (δ β : ℝ) (hδ : 0 < δ) (hδ' : (1:ℝ)/3 + δ ≤ 1) (hβ : β < 4) :
    ∀ᶠ n : ℕ in atTop, ∀ W, admissible ((1:ℝ)/3+δ) n W →
      (∑ j ∈ range W, (|D (n+2*j)|/((n+2*j:ℕ):ℝ))^2) ≤ (W:ℝ)/(log n)^β := by
  filter_upwards [endpoint δ hδ hδ', saving_le_power β hβ] with n h hi
  intro W hw
  refine (h W hw).trans ?_
  simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg W)

theorem sqrt_power (β : ℝ) (hβ : β < 4) :
    ∀ᶠ n : ℕ in atTop,
      (∑ j ∈ range n.sqrt, (|D (n+2*j)|/((n+2*j:ℕ):ℝ))^2) ≤ (n.sqrt:ℝ)/(log n)^β := by
  filter_upwards [power_window (1/12) β (by norm_num) (by norm_num) hβ,
    sqrt_window ((1:ℝ)/3+1/12) (by norm_num)] with n h hs
  exact h _ hs

end
end GoldbachLocal.Adaptive
