import GoldbachLocal.Spectrum
import GoldbachLocal.AdaptiveScales
import GoldbachLocal.AdaptiveKernel

-- SPDX-License-Identifier: Apache-2.0
namespace GoldbachLocal.Adaptive
open Real Filter Finset MeasureTheory
noncomputable section

def radius (n L r : ℝ) := r*L^2/n
def localBound (n L T r : ℝ) := 5000000000*n*T^4/(L^2*r)
def massBound (n L T r : ℝ) := 10000000000*n*r*T^3/L^2
def unitCost (n H L T : ℝ) := 10^26*H*n^2*T^7/L^4

theorem mass_bound {n L T r : ℝ} (hn : 0 < n) (hl : 0 < L) (ht : 0 < T) (hr : 0 < r) :
    16 * radius n L r * T * (height n L T)^2 ≤ massBound n L T r := by
  unfold radius height massBound
  field_simp
  norm_num

theorem local_bound {n H X L T r : ℝ}
    (hn : 0 < n) (hL : 1 ≤ L) (hT : 1 ≤ T) (hr : 1 ≤ r) (hr3 : r ≤ L^3)
    (hh : L^5 ≤ H) (hx : X ≤ 2*n) :
    3*(n/L^5) + 300*X/(2*H) + 50000000/(radius n L r/T^4)
      + 8*(height n L T)^2 * (radius n L r/T^4)/(r^2/T^4) ≤ localBound n L T r := by
  have hp : 0 < L := zero_lt_one.trans_le hL
  have ht : 0 < T := zero_lt_one.trans_le hT
  have ha : 0 < r := zero_lt_one.trans_le hr
  have ht4 : 1 ≤ T^4 := one_le_pow₀ hT
  let u := n*T^4/(L^2*r)
  have hu : 0 ≤ u := by unfold u; positivity
  have hA : n/L^5 ≤ u := by
    apply div_le_div₀ (by positivity) (by simpa using mul_le_mul_of_nonneg_left ht4 hn.le)
      (by positivity)
    calc
      _ ≤ L^2 * L^3 := by gcongr
      _ = _ := by ring
  have hB : 300*X/(2*H) ≤ 300*u := by
    calc
      _ ≤ 300*(2*n)/(2*L^5) := div_le_div₀ (by positivity) (by gcongr) (by positivity) (by gcongr)
      _ = 300*(n/L^5) := by field_simp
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

theorem small_cost {n H L T r : ℝ} (hn : 0 < n) (hH : 0 < H) (hl : 0 < L)
    (ht : 1 ≤ T) (hr : 1 ≤ r) (hs : r < 60) :
    2 * H * (massBound n L T r)^2 ≤ unitCost n H L T := by
  have hp := zero_lt_one.trans_le ht
  unfold massBound unitCost
  field_simp
  have h2 := pow_le_pow_left₀ (zero_le_one.trans hr) hs.le 2
  nlinarith only [h2, ht]

theorem shell_cost {n H L T r : ℝ} (hn : 0 < n) (hH : 0 < H) (hl : 0 < L)
    (ht : 0 < T) (hr : 0 < r) :
    8 * H * localBound n L T (r/2) * massBound n L T r ≤ unitCost n H L T := by
  unfold localBound massBound unitCost
  field_simp
  norm_num

theorem terminal_cost {n H L T : ℝ} (hn : 0 < n) (hH : 0 < H) (hl : 0 < L)
    (ht : 1 ≤ T) :
    8*H*localBound n L T (L^3)*(48*n*L) ≤ unitCost n H L T := by
  have hp := zero_lt_one.trans_le ht
  unfold localBound unitCost
  field_simp
  linarith only [show 1 ≤ T^3 from one_le_pow₀ ht]

theorem total_cost {n H L T : ℝ} (hn : 0 < n) (hH : 0 < H) (hL : 0 < L) (hT : 1 ≤ T) :
    2*(10^29*H*n^2*T^9/L^4) + H*(100000000000*n*T^2/L^2)^2
      ≤ H/2*n^2 * (10^30*T^9/L^4) := by
  have hp := zero_lt_one.trans_le hT
  field_simp
  linarith only [show 1 ≤ T^5 from one_le_pow₀ hT]

/-- A weighted square inequality avoids an exponential loss in the depth. -/
theorem weighted_split {f : ℝ → ℂ} (hf : Continuous f) (n H : ℕ)
    {S V : Set ℝ} (hS : MeasurableSet S) (hV : MeasurableSet V) (t : ℝ) (ht : 0 ≤ t) :
    t*moment n H f S ≤ (t^2+t)*moment n H f (S ∩ V) + (t+1)*moment n H f (S \ V) := by
  unfold moment
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun m _ => ?_
  have ht' : S \ V = S \ (S ∩ V) := by ext; simp
  have he : four (S \ V) f m = four S f m - four (S ∩ V) f m := by
    let F := fun (u : ℝ) => f u ^ 2 * Complex.exp
      (((2 * Real.pi * (-(m:ℝ)*u):ℝ):ℂ)*Complex.I)
    have hc : Continuous F := by unfold F; fun_prop
    have hi : Integrable F unitVol :=
      (hc.intervalIntegrable (μ := volume) (0:ℝ) 1).1
    rw [ht']
    unfold four
    simp_rw [Set.indicator_sdiff (Set.inter_subset_left : S ∩ V ⊆ S), Pi.sub_apply]
    exact integral_sub (hi.indicator hS) (hi.indicator (hS.inter hV))
  have hsum : four S f m = four (S ∩ V) f m + four (S \ V) f m := by
    rw [he]
    abel
  rw [hsum]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2) ht).trans ?_
  linarith only [sq_nonneg (t*‖four (S ∩ V) f m‖ - ‖four (S \ V) f m‖)]

/-- Peel until r < 60. The sum of square roots of the prices grows
    logarithmically in r. -/
theorem peel {n H : ℕ} {f : ℝ → ℂ} (hf : Continuous f)
    (U : Set ℝ) (V : ℝ → Set ℝ) {K L : ℝ} (hK : 0 ≤ K)
    (hm : ∀ r, MeasurableSet (V r))
    (small : ∀ r, 1 ≤ r → r < 60 → ∀ S, MeasurableSet S → S ⊆ U \ V r →
      moment n H f S ≤ K)
    (layer : ∀ r, 60 ≤ r → r ≤ L^3 → ∀ S, MeasurableSet S → S ⊆ U \ V r →
      S ⊆ V (r/2) → moment n H f S ≤ K)
    (r : ℝ) (hr : 1 ≤ r) (hr3 : r ≤ L^3) :
    ∀ S, MeasurableSet S → S ⊆ U \ V r → moment n H f S ≤ (1+2*log r)^2*K := by
  obtain ⟨k,hk⟩ := exists_nat_ge r
  induction k generalizing r with
  | zero =>
    rw [Nat.cast_zero] at hk
    linarith
  | succ k ih =>
    intro S hS hs
    by_cases h4 : r < 60
    · exact (small r hr h4 S hS hs).trans
        (le_mul_of_one_le_left hK (one_le_pow₀ (by linarith only [log_nonneg hr])))
    let a := r/2
    have ha : 30 ≤ a := by unfold a; linarith only [h4]
    have h1a : 1 ≤ a := by linarith only [ha]
    have ha3 : a ≤ L^3 := by unfold a; linarith only [hr3,hr]
    have hak : a ≤ (k:ℝ) := by
      rw [Nat.cast_succ] at hk
      unfold a
      linarith only [h4,hk]
    have h₁ := layer r (not_lt.mp h4) hr3 (S ∩ V a) (hS.inter (hm a))
      (fun _ h => hs h.1) Set.inter_subset_right
    let t := 1+2*log a
    have ht : 0 < t := by unfold t; linarith only [log_nonneg h1a]
    have h₂ : moment n H f (S \ V a) ≤ t^2*K :=
      ih a h1a ha3 hak (S \ V a) (hS.diff (hm a)) (fun _ h => ⟨(hs h.1).1, h.2⟩)
    have hlog : t+1 ≤ 1+2*log r := by
      unfold t a
      rw [Real.log_div (by linarith only [hr]) (by norm_num)]
      linarith only [Real.log_two_gt_d9]
    have hF : moment n H f S ≤ (t+1)^2*K := by
      apply le_of_mul_le_mul_left _ ht
      refine (weighted_split hf n H hS (hm a) t ht.le).trans ?_
      refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ t^2+t by positivity))
        (mul_le_mul_of_nonneg_left h₂ (show 0 ≤ t+1 by positivity))).trans_eq ?_
      ring
    exact hF.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlog 2) hK)

theorem summed {n H : ℕ} {L T : ℝ} (hn : 0 < (n:ℝ)) (hh : 1 ≤ H)
    (hl : 4^15 ≤ L) (ht : 1 ≤ T) (hlog : log L = T)
    {f : ℝ → ℂ} (hf : Continuous f) (hp : Function.Periodic f 1)
    {U : Set ℝ} (hU : MeasurableSet U) (hsU : U ⊆ Set.Ioc (0:ℝ) (1/4))
    (V : ℝ → Set ℝ) (hm : ∀ r, MeasurableSet (V r))
    (harea : ∀ r, 1 ≤ r → r ≤ L^3 →
      unitVol.real (U \ V r) ≤ 16*radius n L r*T)
    (hcap : ∀ t ∈ U, ‖f t‖ ≤ height n L T)
    (hglobal : (∫ t, ‖f t‖^2 ∂unitVol) ≤ 48*n*L)
    (hwin : ∀ a, 30 ≤ a → a ≤ L^3 → ∀ S : Set ℝ, MeasurableSet S → S ⊆ U → S ⊆ V a →
      windowInput S f H (localBound n L T a)) :
    moment n H f U ≤ 10^29*(H:ℝ)*n^2*T^9/L^4 := by
  have hL : 0 < L := lt_of_lt_of_le (by norm_num) hl
  have hT : 0 < T := zero_lt_one.trans_le ht
  have hH : 0 < (H:ℝ) := by exact_mod_cast hh
  have h₃ : 60 ≤ L^3 := by
    exact le_trans (by norm_num : (60:ℝ) ≤ (4^15)^3)
      (pow_le_pow_left₀ (by positivity) hl 3)
  let K := unitCost n H L T
  have hK : 0 ≤ K := by unfold K unitCost; positivity
  have ha (r : ℝ) (hr : 1 ≤ r) (hr3 : r ≤ L^3) (S : Set ℝ) (hs : S ⊆ U \ V r) :
      unitVol.real S * (height n L T)^2 ≤ massBound n L T r :=
    (mul_le_mul_of_nonneg_right ((measureReal_mono hs).trans (harea r hr hr3))
      (sq_nonneg _)).trans (mass_bound hn hL hT (zero_lt_one.trans_le hr))
  have small (r : ℝ) (hr : 1 ≤ r) (h4 : r < 60)
      (S : Set ℝ) (hS : MeasurableSet S) (hs : S ⊆ U \ V r) : moment n H f S ≤ K := by
    have hb : ∀ m, ‖four S f m‖ ≤ massBound n L T r :=
      fun m => (four_bound m hS (fun t ht' => hcap t (hs ht').1)).trans
        (ha r hr (h4.le.trans h₃) S hs)
    refine le_trans ?_ (small_cost hn hH hL ht hr h4)
    unfold moment
    refine (sum_le_sum (g := fun _ => (massBound n L T r)^2)
      (fun m _ => pow_le_pow_left₀ (norm_nonneg _) (hb m) 2)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact_mod_cast (show (Icc n (n+H)).card ≤ 2*H by rw [Nat.card_Icc]; omega)
  have layer (r : ℝ) (hr : 60 ≤ r) (hr3 : r ≤ L^3) (S : Set ℝ)
      (hS : MeasurableSet S) (hs : S ⊆ U \ V r) (hsv : S ⊆ V (r/2)) :
      moment n H f S ≤ K := by
    have hr0 : 0 < r := by linarith only [hr]
    have hs' : S ⊆ U := fun _ h => (hs h).1
    have hb := (restricted_energy hS (fun t ht' => hcap t (hs' ht'))).trans
      (ha r (by linarith only [hr]) hr3 S hs)
    refine le_trans ?_ (shell_cost hn hH hL hT hr0)
    exact window_on_layer hS (hs'.trans hsU) hf hp n H hh
      (by unfold localBound; positivity) (by unfold massBound; positivity) hb
      (hwin (r/2) (by linarith only [hr]) (by linarith only [hr3,hr]) S hS hs' hsv)
  have hlow := peel hf U V hK hm small layer (L^3) (by linarith only [h₃]) le_rfl
    (U \ V (L^3)) (hU.diff (hm _)) Set.Subset.rfl
  have high : moment n H f (U ∩ V (L^3)) ≤ K := by
    refine le_trans ?_ (terminal_cost hn hH hL ht)
    exact window_on_layer (hU.inter (hm _)) (Set.inter_subset_left.trans hsU) hf hp n H hh
      (by unfold localBound; positivity) (by positivity) ((restricted_global hf _).trans hglobal)
      (hwin _ (by linarith only [h₃]) le_rfl _ (hU.inter (hm _))
        Set.inter_subset_left Set.inter_subset_right)
  rw [Real.log_pow, hlog] at hlow
  norm_num only [Nat.cast_ofNat] at hlow
  have ht2 : 1 ≤ T^2 := one_le_pow₀ ht
  have hfac : 2 + 2 * (1+2*(3*T))^2 ≤ 1000*T^2 := by nlinarith only [ht,ht2]
  refine (moment_split hf n H hU (hm (L^3))).trans ?_
  calc
    _ ≤ 2*K + 2*((1+2*(3*T))^2*K) :=
      add_le_add (mul_le_mul_of_nonneg_left high (by norm_num))
        (mul_le_mul_of_nonneg_left hlow (by norm_num))
    _ = (2+2*(1+2*(3*T))^2)*K := by ring
    _ ≤ 1000*T^2*K := mul_le_mul_of_nonneg_right hfac hK
    _ = _ := by unfold K unitCost; ring

end
end GoldbachLocal.Adaptive
