import GoldbachLocal.AdaptiveScales

-- SPDX-License-Identifier: Apache-2.0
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
