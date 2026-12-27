import GoldbachLocal.AdaptiveMoment

-- SPDX-License-Identifier: Apache-2.0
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

/-- The integer cutoff may jump once. A uniform constant bound for
    the change in its square is enough here. -/
theorem log_square_step {n m X : ℝ} (hn : 0 < n) (hm : n ≤ m) (hX : m ≤ X)
    (hL : 2 ≤ log n) (hd : X-n ≤ n/(log n)^8) :
    (log m)^2 - (log n)^2 ≤ 1 := by
  have hm0 : 0 < m := hn.trans_le hm
  have hl : 0 < log n := by linarith only [hL]
  have hx : log m - log n ≤ 1/(log n)^8 := by
    rw [← Real.log_div hm0.ne' hn.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hm0 hn)).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ hn]
    rw [add_mul, one_mul, show 1/(log n)^8*n = n/(log n)^8 by ring]
    linarith only [hd,hX]
  have h8 : 1 ≤ log n ^ 8 := one_le_pow₀ (by linarith only [hL])
  have hc : log m + log n ≤ 3*log n := by
    linarith only [hx,one_div_le_one_div_of_le zero_lt_one h8,hL]
  have h7 : 3 ≤ log n ^ 7 :=
    le_trans (by norm_num : (3:ℝ) ≤ 2^7) (pow_le_pow_left₀ (by norm_num) hL 7)
  have hp := Real.log_le_log hn hm
  calc
    _ = (log m-log n)*(log m+log n) := by ring
    _ ≤ 1/(log n)^8 * (3*log n) := mul_le_mul hx hc (by linarith only [hp,hL]) (by positivity)
    _ ≤ 1 := by field_simp; exact h7

theorem change_cost {n L T : ℝ} (hn : 0 < n) (hl : 0 < L) (ht : 1 ≤ T) :
    40*L^2/n * (height n L T)^2 + 210*n/L^2 ≤ 100000000000*n*T^2/L^2 := by
  unfold height
  field_simp
  linarith only [show 1 ≤ T^2 from one_le_pow₀ ht]

end
end GoldbachLocal.Adaptive
