import Mathlib

-- SPDX-License-Identifier: Apache-2.0
/- Real-to-integral window conversion, the scale restrictions in the
   Perelli–Pintz input and the explicit logarithmic saving. -/
namespace GoldbachLocal
open Finset Filter Real

noncomputable def saving (n : ℕ) : ℝ :=
  10^24 * (Real.log (Real.log (n:ℝ)))^4 / (Real.log (n:ℝ))^2

def admissible (d : ℝ) (n W : ℕ) : Prop :=
  (n:ℝ)^d ≤ W ∧ ((2*W:ℕ):ℝ) ≤ n/(Real.log (n:ℝ))^8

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
      1 ≤ Q ∧ 100*(Q:ℝ)^2 ≤ H ∧ 100*(Q:ℝ)^3 ≤ X ∧ 1 ≤ L ∧ 1 ≤ T ∧ 4^15 ≤ L ∧
      L^3 ≤ H ∧
      c * X * Real.log (X:ℝ)^(-(5:ℝ)) ≤ (n:ℝ)/L^3 := by
  have tn : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have tl := Real.tendsto_log_atTop.comp tn
  have tt := Real.tendsto_log_atTop.comp tl
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp
    ((tn.eventually (logarithmic_room 100 (B * ↑(2:ℕ)) d hd)).and
     (tn.eventually (logarithmic_room 100 (B * ↑(3:ℕ)) 1 zero_lt_one)))
  filter_upwards [Filter.eventually_ge_atTop M, Filter.eventually_ge_atTop (4:ℕ),
    tl.eventually_ge_atTop 1, tl.eventually_ge_atTop (2*c), tt.eventually_ge_atTop 1,
    tl.eventually_ge_atTop (4^15),
    tn.eventually (logarithmic_room 1 (3:ℕ) d hd)]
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
      _ ≤ c * (2*n) * L^3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx2 hc.le) (by positivity)
      _ = (n:ℝ) * (2*c * L^3) := by ring
      _ ≤ (n:ℝ) * (L^2 * L^3) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2c (by positivity)) hn0.le
      _ = (n:ℝ) * L^5 := by ring
      _ ≤ _ := by gcongr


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

theorem saving_le_power (β : ℝ) (hβ : β < 2) :
    ∀ᶠ n : ℕ in atTop, saving n ≤ 1/(Real.log (n:ℝ))^β := by
  have tn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have tl := Real.tendsto_log_atTop.comp tn
  filter_upwards [tl.eventually_ge_atTop 1,
    tl.eventually (logarithmic_room (10^24) (4:ℕ) (2-β) (sub_pos.mpr hβ))] with n hl h
  have hL : 0 < Real.log (n:ℝ) := zero_lt_one.trans_le hl
  unfold saving
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hh : 10^24 * (log (log n))^4 ≤ log n ^ (2-β) := by
    simpa only [Real.rpow_natCast, Function.comp_apply] using h
  refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ log n ^ β)).trans_eq ?_
  rw [← Real.rpow_add hL, sub_add_cancel, Real.rpow_two]

theorem whole_window {n W : ℕ} (hn : 1 < n) (D : ℕ → ℝ) (w : ℕ → ℂ)
    (E A B : ℝ)
    (he : ∀ m, n ≤ m → m ≤ n + 2*W → |D m| ≤ ‖w m‖ + E)
    (hs : (∑ m ∈ Finset.Icc n (n + 2*W), ‖w m‖^2) ≤ A)
    (hc : 2*A + ((2*W:ℕ):ℝ)*E^2 ≤ ((2*W:ℕ):ℝ)/2*n^2*B) :
    (∑ j ∈ Finset.range W, (|D (n+2*j)|/((n+2*j:ℕ):ℝ))^2) ≤ (W:ℝ)*B := by
  let f (j : ℕ) := n + 2*j
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hmem (j) (hj : j ∈ Finset.range W) : f j ∈ Finset.Icc n (n + 2*W) := by
    simp only [Finset.mem_range, Finset.mem_Icc, f] at hj ⊢
    omega
  have hw : (∑ j ∈ Finset.range W, ‖w (f j)‖^2) ≤ A := by
    apply le_trans _ hs
    refine Finset.sum_le_sum_of_injOn f ?_ ?_ (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
    · intro i _ j _ hij
      unfold f at hij
      omega
    · intro m hm
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hm
      exact hmem j hj
  have hb (j) (hj : j ∈ Finset.range W) :
      (|D (f j)|/(f j:ℝ))^2 * (n:ℝ)^2 ≤ 2 * ‖w (f j)‖^2 + 2 * E^2 := by
    obtain ⟨hl,hr⟩ := mem_Icc.mp (hmem j hj)
    have hk : (n:ℝ) ≤ f j := by exact_mod_cast hl
    have h1 := div_le_div_of_nonneg_left (abs_nonneg (D (f j))) hn0 hk
    have h2 := ((le_div_iff₀ hn0).mp h1).trans (he (f j) hl hr)
    rw [← mul_pow]
    refine (pow_le_pow_left₀ (by positivity) h2 2).trans ?_
    linarith only [sq_nonneg (‖w (f j)‖ - E)]
  apply le_of_mul_le_mul_right _ (pow_pos hn0 2)
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum hb).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  push_cast at hc
  calc
    _ ≤ 2*A + (W:ℝ)*(2*E^2) := by linarith only [hw]
    _ = 2*A + 2*(W:ℝ)*E^2 := by ring
    _ ≤ 2*(W:ℝ)/2*n^2*B := hc
    _ = _ := by ring


end GoldbachLocal
