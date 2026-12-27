import Mathlib
import Conjectures.Goldbach.AtgWheelAssembly
import Conjectures.Goldbach.AtgWheelTail
import Conjectures.Goldbach.AtgQuarterMixedSaving
import Conjectures.Goldbach.AtgOriginResidualSaving
import Conjectures.Goldbach.AtgResidualMajor
import GoldbachLocal.Consequences

-- SPDX-License-Identifier: Apache-2.0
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

theorem large_pair_floor :
    eventuallyEven fun n => loss n ≤ 1/8 →
      (293/500 : ℝ)*n ≤ (ordered n : ℝ) * (Real.log (n:ℝ))^2 := by
  obtain ⟨N,hN,h⟩ := transfer
  refine ⟨N,hN,?_⟩
  intro n hn he hc
  exact le_trans (by linarith only [h n hn he,
    mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) n)]) (to_pairs n)


def scarce (n W : ℕ) (c : ℝ) : Finset ℕ :=
  (range W).filter fun j =>
    let m := n+2*j
    (ordered m:ℝ)*(Real.log (m:ℝ))^2 ≤ c*m

def missed (n W : ℕ) : Finset ℕ :=
  (range W).filter fun j =>
    ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n+2*j = p+q

theorem missed_subset {n W : ℕ} : missed n W ⊆ scarce n W 0 := by
  intro j hj
  obtain ⟨hw,hm⟩ := mem_filter.mp hj
  have he : ordered (n+2*j) = 0 := by
    unfold ordered
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨hr,ha,hb⟩ := mem_filter.mp hp
    have := (mem_Icc.mp hr).2
    exact hm ⟨p,n+2*j-p,ha,hb,by omega⟩
  exact mem_filter.mpr ⟨hw,by simp [he]⟩

theorem scarcity_estimate (δ c a K : ℝ) (hδ : 0 < δ) (hd : (1:ℝ)/3+δ ≤ 1)
    (ha : 0 ≤ a) (hk : 0 ≤ K) (hc : c+4*a = 543/500) (hpay : 1 ≤ K*a^2) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ W : ℕ, admissible ((1:ℝ)/3+δ) n W →
      ((scarce n W c).card:ℝ) ≤ K*W*saving n := by
  obtain ⟨N,hN,hh⟩ := transfer
  filter_upwards [endpoint δ hδ hd, eventually_ge_atTop N] with n he hn
  intro heven W hw
  have h0 : 0 < n := by omega
  have hpoint (j) (hj : j ∈ scarce n W c) :
      1 ≤ K * (|D (n+2*j)|/((n+2*j:ℕ):ℝ))^2 := by
    let m := n+2*j
    have hnm : n ≤ m := Nat.le_add_right _ _
    have hm0 : 0 < (m:ℝ) := by exact_mod_cast h0.trans_le hnm
    have hu : pairMass primes m ≤ c*m := (to_pairs m).trans (mem_filter.mp hj).2
    have hl := hh m (hn.trans hnm) (heven.add (even_two_mul j))
    have hmin : a ≤ loss m := by
      apply le_of_mul_le_mul_left _ hm0
      linarith only [hu,hl,congrArg (fun x => x*(m:ℝ)) hc]
    exact hpay.trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ ha hmin 2).trans (one_sided m)) hk)
  calc
    _ = ∑ _j ∈ scarce n W c, (1:ℝ) := by simp
    _ ≤ ∑ j ∈ scarce n W c, K*(|D (n+2*j)|/((n+2*j:ℕ):ℝ))^2 := sum_le_sum hpoint
    _ ≤ K*((W:ℝ)*saving n) := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hk
      refine le_trans ?_ (he W hw)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ = _ := by ring

/-- Three explicit bounds, covering even targets in all admissible windows.
    The threshold for ordered representations is c*m/(log m)^2. -/
theorem quantitative_windows (δ : ℝ) (hδ : 0 < δ) (hd : (1:ℝ)/3+δ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ W : ℕ, admissible ((1:ℝ)/3+δ) n W →
      ((missed n W).card:ℝ) ≤ 14*W*saving n ∧
      ((scarce n W (293/500)).card:ℝ) ≤ 64*W*saving n ∧
      ((scarce n W 1).card:ℝ) ≤ 2164*W*saving n := by
  filter_upwards [
    scarcity_estimate δ 0 (543/2000) 14 hδ hd (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    scarcity_estimate δ (293/500) (1/8) 64 hδ hd (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    scarcity_estimate δ 1 (43/2000) 2164 hδ hd (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    with n ha hb hc
  intro he W hw
  exact ⟨(Nat.cast_le.mpr (card_le_card missed_subset)).trans (ha he W hw),hb he W hw,hc he W hw⟩

theorem pointwise_consequence (hc : frozenC) :
    eventuallyEven fun n =>
      (293/500 : ℝ)*n ≤ (ordered n : ℝ)*(Real.log (n:ℝ))^2 := by
  obtain ⟨M,hM,hm⟩ := (exact_equivalence local_short).mp hc
  obtain ⟨N,_,hn⟩ := large_pair_floor
  refine ⟨max M N,hM.trans (le_max_left _ _),?_⟩
  intro n h he
  exact hn n ((le_max_right _ _).trans h) he (hm n ((le_max_left _ _).trans h) he)

theorem even_goldbach_consequence (hc : frozenC) :
    eventuallyEven fun n => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n=p+q := by
  obtain ⟨M,hM,hm⟩ := (exact_equivalence local_short).mp hc
  obtain ⟨N,_,hn⟩ := transfer
  refine ⟨max M N,hM.trans (le_max_left _ _),?_⟩
  intro n h he
  have hM' := (le_max_left _ _).trans h
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha := hm n hM' he
  have hb := hn n ((le_max_right _ _).trans h) he
  have hg : good n := by
    by_contra hno
    have hz := mass_zero hno
    linarith only [hb,hz,hp,mul_le_mul_of_nonneg_left ha hp.le]
  obtain ⟨p,hp',hprime,hq⟩ := hg
  have := (mem_Icc.mp hp').2
  exact ⟨p,n-p,hprime,hq,by omega⟩

end
end GoldbachLocal
