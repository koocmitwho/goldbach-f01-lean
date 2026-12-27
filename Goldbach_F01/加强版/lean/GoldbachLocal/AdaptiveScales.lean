import GoldbachLocal.Scales

-- SPDX-License-Identifier: Apache-2.0
namespace GoldbachLocal.Adaptive
open Real Filter Finset

noncomputable def saving (n : ℕ) : ℝ :=
  10^30 * (Real.log (Real.log (n:ℝ)))^9 / (Real.log (n:ℝ))^4

private theorem logarithmic_room (a b d : ℝ) (hd : 0 < d) :
    ∀ᶠ x : ℝ in Filter.atTop, a * (Real.log x) ^ b ≤ x ^ d := by
  filter_upwards [((isLittleO_log_rpow_rpow_atTop b hd).const_mul_left a).eventuallyLE,
    Filter.eventually_ge_atTop (0 : ℝ)] with x hx hx0
  exact (le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0 d)] using hx)

theorem shorter_scales (B c d : ℝ) (hB : 0 < B) (hc : 0 < c)
    (hd : 0 < d) (hd1 : d ≤ 1) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ W : ℕ, admissible d n W →
      let H := 2*W
      let X := n + H
      let L := Real.log (n : ℝ)
      let T := Real.log L
      let Q := ⌊Real.log X ^ B⌋₊
      1 ≤ H ∧ X ≤ 2*n ∧ (H:ℝ) ≤ (n:ℝ)/L^8 ∧ (X:ℝ)^d ≤ H ∧
      1 ≤ Q ∧ 100*(Q:ℝ)^2 ≤ H ∧ 100*(Q:ℝ)^3 ≤ X ∧ 1 ≤ L ∧ 10 + 4*B ≤ T ∧ 4^15 ≤ L ∧
      L^5 ≤ H ∧
      c * X * Real.log (X:ℝ)^(-(7:ℝ)) ≤ (n:ℝ)/L^5 := by
  have tn : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have tl := Real.tendsto_log_atTop.comp tn
  have tt := Real.tendsto_log_atTop.comp tl
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp
    ((tn.eventually (logarithmic_room 100 (B * ↑(2:ℕ)) d hd)).and
     (tn.eventually (logarithmic_room 100 (B * ↑(3:ℕ)) 1 zero_lt_one)))
  filter_upwards [Filter.eventually_ge_atTop M, Filter.eventually_ge_atTop (4:ℕ),
    tl.eventually_ge_atTop 1, tl.eventually_ge_atTop (2*c), tt.eventually_ge_atTop (10 + 4*B),
    tl.eventually_ge_atTop (4^15),
    tn.eventually (logarithmic_room 1 (5:ℕ) d hd)]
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
    rw [Real.rpow_neg hD0, Real.rpow_ofNat, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ c * (2*n) * L^5 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx2 hc.le) (by positivity)
      _ = (n:ℝ) * (2*c * L^5) := by ring
      _ ≤ (n:ℝ) * (L^2 * L^5) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2c (by positivity)) hn0.le
      _ = (n:ℝ) * L^7 := by ring
      _ ≤ _ := by gcongr

theorem saving_le_power (β : ℝ) (hβ : β < 4) :
    ∀ᶠ n : ℕ in atTop, saving n ≤ 1/(Real.log (n:ℝ))^β := by
  have tn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have tl := Real.tendsto_log_atTop.comp tn
  filter_upwards [tl.eventually_ge_atTop 1,
    tl.eventually (logarithmic_room (10^30) (9:ℕ) (4-β) (sub_pos.mpr hβ))] with n hl h
  have hL : 0 < Real.log (n:ℝ) := zero_lt_one.trans_le hl
  unfold saving
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hh : 10^30 * (log (log n))^9 ≤ log n ^ (4-β) := by
    simpa only [Real.rpow_natCast, Function.comp_apply] using h
  refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ log n ^ β)).trans_eq ?_
  rw [← Real.rpow_add hL, sub_add_cancel, Real.rpow_ofNat]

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
