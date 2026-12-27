import Mathlib

-- SPDX-License-Identifier: Apache-2.0
/- The layer parameter is r, the denominator cutoff r⁶, and the removed
   radius r³ L²/n. L = log n and T = log L. -/
namespace GoldbachLocal
open Finset Real Filter MeasureTheory
noncomputable section

def width (n L r : ℝ) := r^3 * L^2 / n
def height (n L T : ℝ) := 24000 * n * T / L^2
def bandM (n L T r : ℝ) := 5000000000 * n * T^2 / (L^2*r^3)
def bandA (n L T r : ℝ) := 2304000000 * n * r^9 * T^2 / L^2
def allowance (n H L T r : ℝ) := 10^22 * H * n^2 * T^4 * r^3 / L^3

theorem mass_cost {n L T r : ℝ} (hn : 0 < n) (hl : 0 < L) :
    4 * r^6 * width n L r * (height n L T)^2 = bandA n L T r := by
  unfold width height bandA
  field_simp
  ring

theorem layer_local_cost {n H X L T r : ℝ}
    (hn : 0 < n) (hL : 1 ≤ L) (hT : 1 ≤ T) (hr : 1 ≤ r) (hr3 : r^3 ≤ L)
    (hh : L^3 ≤ H) (hx : X ≤ 2*n) :
    3*(n/L^3) + 300*X/(2*H) + 50000000/width n L r
      + 8*(height n L T)^2 * width n L r/r^6 ≤ bandM n L T r := by
  have hp : 0 < L := zero_lt_one.trans_le hL
  have ht : 0 < T := zero_lt_one.trans_le hT
  have ha : 0 < r := zero_lt_one.trans_le hr
  have ht2 : 1 ≤ T^2 := one_le_pow₀ hT
  let u := n*T^2/(L^2*r^3)
  have hu : 0 ≤ u := by unfold u; positivity
  have hA : n/L^3 ≤ u := by
    apply div_le_div₀ (by positivity) (by simpa using mul_le_mul_of_nonneg_left ht2 hn.le)
      (by positivity)
    calc
      _ ≤ L^2 * L := by gcongr
      _ = _ := by ring
  have hB : 300*X/(2*H) ≤ 300*u := by
    calc
      _ ≤ 300*(2*n)/(2*L^3) := div_le_div₀ (by positivity) (by gcongr) (by positivity) (by gcongr)
      _ = 300*(n/L^3) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hA (by norm_num)
  have hC : 50000000/width n L r ≤ 50000000*u := by
    unfold width u
    calc
      _ = 50000000*(n/(L^2*r^3)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left ht2 hn.le)
          (by positivity)) (by norm_num)
  have hD : 8*(height n L T)^2 * width n L r/r^6 = 4608000000*u := by
    unfold height width u
    field_simp
    ring
  have he : bandM n L T r = 5000000000*u := by unfold bandM u; ring
  rw [he]
  linarith only [hA,hB,hC,hD,hu]

theorem layer_base_cost {n H L T r : ℝ} (hH : 0 ≤ H) (hL : 4^15 ≤ L)
    (hr : 1 ≤ r) (h4 : r < 4) :
    2 * H * (bandA n L T r)^2 ≤ allowance n H L T r := by
  have ha : 0 < r := zero_lt_one.trans_le hr
  have hl : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have h15 : r^15 ≤ L := (pow_le_pow_left₀ ha.le h4.le 15).trans hL
  let w := H * n^2 * T^4 * r^3 / L^3
  have hw : 0 ≤ w := by unfold w; positivity
  calc
    _ = (2 * 2304000000^2) * w * (r^15/L) := by unfold bandA w; ring
    _ ≤ (2 * 2304000000^2) * w * 1 := mul_le_mul_of_nonneg_left
      ((div_le_one hl).mpr h15) (by positivity)
    _ ≤ 10^22 * w := by linarith only [hw]
    _ = _ := by unfold w allowance; ring

theorem layer_step_cost {n H L T r : ℝ} (hH : 0 ≤ H)
    (hr : 1 ≤ r) (hr3 : r^3 ≤ L) :
    2 * (8 * H * bandM n L T (r/2) * bandA n L T r)
      + 2 * allowance n H L T (r/2) ≤ allowance n H L T r := by
  have ha : 0 < r := zero_lt_one.trans_le hr
  have hl : 0 < L := lt_of_lt_of_le (by positivity) hr3
  let w := H * n^2 * T^4 * r^3 / L^3
  have hw : 0 ≤ w := by unfold w; positivity
  have hb : 8 * H * bandM n L T (r/2) * bandA n L T r =
      (8*8*5000000000*2304000000) * w * (r^3/L) := by
    unfold bandM bandA w
    field_simp
    ring
  have hc : allowance n H L T (r/2) = (10^22/8)*w := by unfold allowance w; ring
  have hd : allowance n H L T r = 10^22*w := by unfold allowance w; ring
  rw [hb,hc,hd]
  linarith only [hw, mul_le_mul_of_nonneg_left ((div_le_one hl).mpr hr3) hw]

theorem layer_top_cost {n H L T r : ℝ} (hH : 0 ≤ H)
    (hL : 0 < L) (hT : 1 ≤ T) (he : r^3 = L) :
    2*(8*H*bandM n L T r*(48*n*L)) + 2*allowance n H L T r
      ≤ 3*10^22*H*n^2*T^4/L^2 := by
  unfold allowance bandM
  rw [he]
  have ht2 : 1 ≤ T^2 := one_le_pow₀ hT
  field_simp
  linarith only [mul_le_mul_of_nonneg_left ht2
    (show 0 ≤ H*n^2 by positivity), show 0 ≤ H*n^2 by positivity]

theorem layer_total_cost {n H L T : ℝ} (hH : 0 ≤ H) (hL : 0 < L) :
    2*(3*10^22*H*n^2*T^4/L^2) + H*(100000000000*n*T^2/L)^2
      ≤ H/2*n^2 * (10^24*T^4/L^2) := by
  field_simp
  nlinarith only [show 0 ≤ H*n^2*T^4 by positivity]

/-- Dyadic decomposition of a moving cutoff.  The proof does not need
    the good sets V r to be nested. -/
theorem peel_layers {n H L T : ℝ} (hH : 0 ≤ H) (hL : 4^15 ≤ L)
    (U : Set ℝ) (V : ℝ → Set ℝ) (F : Set ℝ → ℝ)
    (hm : ∀ r, MeasurableSet (V r))
    (split : ∀ S, MeasurableSet S → S ⊆ U → ∀ a, 2 ≤ a → a^3 ≤ L →
      F S ≤ 2*F (S ∩ V a) + 2*F (S \ V a))
    (small : ∀ r, 1 ≤ r → r < 4 → ∀ S, MeasurableSet S → S ⊆ U \ V r →
      F S ≤ 2*H*(bandA n L T r)^2)
    (layer : ∀ a r, 2 ≤ a → a^3 ≤ L → 1 ≤ r → r^3 ≤ L →
      ∀ S, MeasurableSet S → S ⊆ U \ V r → S ⊆ V a →
      F S ≤ 8*H*bandM n L T a*bandA n L T r)
    (r : ℝ) (hr : 1 ≤ r) (hr3 : r^3 ≤ L) :
    ∀ S, MeasurableSet S → S ⊆ U \ V r → F S ≤ allowance n H L T r := by
  obtain ⟨k,hk⟩ := exists_nat_ge r
  induction k generalizing r with
  | zero =>
    simp only [Nat.cast_zero] at hk
    linarith
  | succ k ih =>
    intro S hS hs
    by_cases h4 : r < 4
    · exact (small r hr h4 S hS hs).trans (layer_base_cost hH hL hr h4)
    let a := r/2
    have ha : 2 ≤ a := by unfold a; linarith only [h4]
    have h1a : 1 ≤ a := by linarith only [ha]
    have ha3 : a^3 ≤ L :=
      (pow_le_pow_left₀ (zero_le_one.trans h1a) (show a ≤ r by unfold a; linarith) 3).trans hr3
    have hak : a ≤ (k:ℝ) := by
      rw [Nat.cast_succ] at hk
      unfold a
      linarith only [h4,hk]
    have sub : S ⊆ U := fun _ ht => (hs ht).1
    have h₁ := layer a r ha ha3 hr hr3 (S ∩ V a) (hS.inter (hm a))
      (fun _ ht => hs ht.1) Set.inter_subset_right
    have h₂ : F (S \ V a) ≤ allowance n H L T a :=
      ih a h1a ha3 hak (S \ V a) (hS.diff (hm a)) (fun _ ht => ⟨sub ht.1, ht.2⟩)
    refine (split S hS sub a ha ha3).trans ?_
    exact (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num))
      (mul_le_mul_of_nonneg_left h₂ (by norm_num))).trans (layer_step_cost hH hr hr3)

/-- Finish the decomposition at r³ = L. -/
theorem at_full_scale {n H L T : ℝ} (hH : 0 ≤ H) (hL : 4^15 ≤ L) (hT : 1 ≤ T)
    (U : Set ℝ) (hU : MeasurableSet U) (V : ℝ → Set ℝ) (F : Set ℝ → ℝ)
    (hm : ∀ r, MeasurableSet (V r))
    (split : ∀ S, MeasurableSet S → S ⊆ U → ∀ a, 2 ≤ a → a^3 ≤ L →
      F S ≤ 2*F (S ∩ V a) + 2*F (S \ V a))
    (small : ∀ r, 1 ≤ r → r < 4 → ∀ S, MeasurableSet S → S ⊆ U \ V r →
      F S ≤ 2*H*(bandA n L T r)^2)
    (layer : ∀ a r, 2 ≤ a → a^3 ≤ L → 1 ≤ r → r^3 ≤ L →
      ∀ S, MeasurableSet S → S ⊆ U \ V r → S ⊆ V a →
      F S ≤ 8*H*bandM n L T a*bandA n L T r)
    (main : ∀ r, 2 ≤ r → r^3 = L →
      F (U ∩ V r) ≤ 8*H*bandM n L T r*(48*n*L)) :
    F U ≤ 3*10^22*H*n^2*T^4/L^2 := by
  have hl : 0 < L := lt_of_lt_of_le (by norm_num) hL
  let r := L^((1:ℝ)/3)
  have hr3 : r^3 = L := by
    unfold r
    rw [← Real.rpow_mul_natCast hl.le, show (1:ℝ)/3 * ↑(3:ℕ) = 1 by norm_num, Real.rpow_one]
  have hr : 2 ≤ r := by
    by_contra! ht
    have h0 : 0 ≤ r := Real.rpow_nonneg hl.le _
    have hk := pow_le_pow_left₀ h0 ht.le 3
    linarith only [hk,hr3,hL]
  have hrest := peel_layers hH hL U V F hm split small layer r (by linarith only [hr])
    hr3.le (U \ V r) (hU.diff (hm r)) (Set.Subset.rfl)
  refine (split U hU (Set.Subset.rfl) r hr hr3.le).trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_left (main r hr hr3) (by norm_num))
    (mul_le_mul_of_nonneg_left hrest (by norm_num))).trans (layer_top_cost hH hl hT hr3)

end
end GoldbachLocal
