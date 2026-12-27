import GoldbachLocal.Spectrum
import Conjectures.Goldbach.AtgMovingMinorVariance
import Conjectures.Goldbach.PerelliPintz1993WeightedGoldbachShortIntervalL2
import Conjectures.Goldbach.GmUnsmoothPsiAp

-- SPDX-License-Identifier: Apache-2.0
/- Application to the exact quarter cut. The wheel estimate and part of
   the area argument are adapted from AtgShortLossLogSaving.lean,
   goldbach-proofs 1b5567f69ed87a0a024d48b93b45e278238026ad. -/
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

/-- Closed input from the pinned Dirichlet GRH development. -/
theorem endpoint (δ : ℝ) (hδ : 0 < δ) (hδ' : (1:ℝ)/3 + δ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ W, admissible ((1:ℝ)/3+δ) n W →
      (∑ j ∈ range W, (|D (n+2*j)|/((n+2*j:ℕ):ℝ))^2) ≤ (W:ℝ)*saving n :=
  short_from_data (by linarith only [hδ]) hδ' D actual_cut
    (fun X _ hp hh => KcOmegaVeryShortAsymptotic.ShortParseval.norm_sum_Ioc_ee_le 0 X hp hh)
    (fun _ hq => Conjectures.Goldbach.GmUnsmoothPsiApAux.two_mul_totient_sq_ge hq)
    (fun X Q => KcOmegaVeryShortAsymptotic.MinorArcs.measurableSet_minorArcs X Q Q)
    (fun B hB => PerelliPintzMajor.grh_approx B (2*B) hB)
    (PerelliPintzFinal.local_input LFunction_eq_zero_re 5 δ (by norm_num) hδ)

theorem power_window (δ β : ℝ) (hδ : 0 < δ) (hδ' : (1:ℝ)/3 + δ ≤ 1) (hβ : β < 2) :
    ∀ᶠ n : ℕ in atTop, ∀ W, admissible ((1:ℝ)/3+δ) n W →
      (∑ j ∈ range W, (|D (n+2*j)|/((n+2*j:ℕ):ℝ))^2) ≤ (W:ℝ)/(log n)^β := by
  filter_upwards [endpoint δ hδ hδ', saving_le_power β hβ] with n h hi
  intro W hw
  refine (h W hw).trans ?_
  simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg W)

theorem sqrt_power (β : ℝ) (hβ : β < 2) :
    ∀ᶠ n : ℕ in atTop,
      (∑ j ∈ range n.sqrt, (|D (n+2*j)|/((n+2*j:ℕ):ℝ))^2) ≤ (n.sqrt:ℝ)/(log n)^β := by
  filter_upwards [power_window (1/12) β (by norm_num) (by norm_num) hβ,
    sqrt_window ((1:ℝ)/3+1/12) (by norm_num)] with n h hs
  exact h _ hs

end
end GoldbachLocal
