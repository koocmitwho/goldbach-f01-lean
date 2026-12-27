import Mathlib
import Conjectures.Goldbach.AtgWheelAssembly
import Conjectures.Goldbach.AtgWheelTail

-- SPDX-License-Identifier: Apache-2.0
/- Local solution for L-goldbach-focus-short-poor-count.
   Original short-window budget: AtgShortLossLogSaving (D02).
   The prime diagonal, model evaluation and full-arc expansion adapt
   RedWeightedMultiplicity (R03), AtgQuarterWeightedTransfer and
   AtgWheelAssembly from goldbach-proofs at
   1b5567f69ed87a0a024d48b93b45e278238026ad.
   Here the loss condition is used at one even m at a time. Reflection,
   the moving midpoint, the uniform log comparison and the count on [1,H)
   are handled before invoking the eventual short-window estimate. -/
namespace AtgFocusPoor
open Finset Real Filter
open scoped Classical
noncomputable section

def Ev (P : ℕ → Prop) : Prop :=
  ∃ N : ℕ, 40003 ≤ N ∧ ∀ n ≥ N, Even n → P n

def pairs (m : ℕ) : Finset ℕ :=
  (Icc 3 (m-3)).filter fun x => x.Prime ∧ (m-x).Prime

def left (n j : ℕ) : Finset ℕ :=
  (Icc 3 (n/2)).filter fun x => x.Prime ∧ (n+2*j-x).Prime

def rich (n j : ℕ) : Prop := (n:ℝ) ≤ 1000*((left n j).card:ℝ)*(log n)^2

def weight (m : ℕ) : ℝ := ∑ x ∈ pairs m, log x * log (m-x:ℕ)

theorem weight_le (m : ℕ) :
    weight m ≤ ((pairs m).card:ℝ)*(log m)^2 := by
  unfold weight
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨h,px,py⟩ := mem_filter.mp hx
  have hm := (mem_Icc.mp h).2
  have hxm : x ≤ m := by omega
  rw [sq]
  exact mul_le_mul
    (Real.log_le_log (by exact_mod_cast px.pos) (by exact_mod_cast hxm))
    (Real.log_le_log (by exact_mod_cast py.pos) (by exact_mod_cast Nat.sub_le m x))
    (Real.log_nonneg (by exact_mod_cast py.one_le))
    (Real.log_nonneg (by exact_mod_cast (px.one_le.trans hxm)))

/-- Reflection is an involution. The midpoint may be counted twice in
    the upper bound, and the moving midpoint adds exactly j slots. -/
theorem fold (n j : ℕ) :
    (pairs (n+2*j)).card ≤ 2*((left n j).card+j) := by
  let m := n+2*j
  let T := left n j ∪ Ioc (n/2) (m/2)
  have ht : T.card ≤ (left n j).card + j := by
    refine (card_union_le _ _).trans ?_
    rw [Nat.card_Ioc]
    unfold m
    omega
  have half (x : ℕ) (hx : x ∈ pairs m) (hu : x ≤ m/2) : x ∈ T := by
    obtain ⟨hr,hp,hq⟩ := mem_filter.mp hx
    by_cases h : x ≤ n/2
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hr).1,h⟩,hp,hq⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨not_le.mp h,hu⟩)
  have sub : pairs m ⊆ T ∪ T.image (fun x => m-x) := by
    intro x hx
    by_cases h : x ≤ m/2
    · exact mem_union_left _ (half x hx h)
    · obtain ⟨hr,hp,hq⟩ := mem_filter.mp hx
      obtain ⟨hl,hu⟩ := mem_Icc.mp hr
      have he : m-(m-x) = x := by omega
      have hy : m-x ∈ pairs m := mem_filter.mpr
        ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hq,by rw [he]; exact hp⟩
      exact mem_union_right _ (mem_image.mpr ⟨m-x,half _ hy (by omega),he⟩)
  exact ((card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add ht
    (card_image_le.trans ht)))).trans_eq (two_mul _).symm

theorem endpoint_slack :
    ∀ᶠ n : ℕ in atTop, 1000 * (n.sqrt:ℝ) * (log n)^2 ≤ (n:ℝ) := by
  have tn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := ((isLittleO_log_rpow_rpow_atTop (2:ℕ)
    (by norm_num : 0 < (1:ℝ)/2)).const_mul_left (1000:ℝ)).eventuallyLE
  filter_upwards [tn.eventually h] with n hn
  have hh : 1000 * (log n)^2 ≤ Real.sqrt (n:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    refine (le_abs_self _).trans ?_
    simpa only [Real.norm_eq_abs,Real.rpow_natCast,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) ((1:ℝ)/2))] using hn
  have hs : (n.sqrt:ℝ) ≤ Real.sqrt n :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast Nat.sqrt_le' n)
  calc
    _ = (n.sqrt:ℝ)*(1000*(log n)^2) := by ring
    _ ≤ Real.sqrt n * Real.sqrt n := mul_le_mul hs hh (by positivity) (by positivity)
    _ = (n:ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)

theorem rich_of_weight {n j : ℕ} (hn : 40003 ≤ n) (hj : j < n.sqrt)
    (hs : 1000 * (n.sqrt:ℝ) * (log n)^2 ≤ (n:ℝ))
    (hm : ((n+2*j:ℕ):ℝ) ≤ 16 * weight (n+2*j)) : rich n j := by
  let m := n+2*j
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnm : n ≤ m := Nat.le_add_right _ _
  have hm2 : m ≤ n^2 := by
    have h := Nat.sqrt_le_self n
    unfold m
    nlinarith
  have hmr : (0:ℝ) < m := hn0.trans_le (Nat.cast_le.mpr hnm)
  have hlm : 0 ≤ log m := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  have hl : log m ≤ 2 * log n := by
    have h := Real.log_le_log hmr (show (m:ℝ) ≤ (n:ℝ)^2 by exact_mod_cast hm2)
    simpa only [Real.log_pow,Nat.cast_ofNat] using h
  have hfold : ((pairs m).card:ℝ) ≤ 2*(((left n j).card:ℝ) + (n.sqrt:ℝ)) := by
    exact_mod_cast (fold n j).trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_left hj.le _))
  have hG : weight m ≤ 2*(((left n j).card:ℝ) + (n.sqrt:ℝ)) * (2*log n)^2 :=
    (weight_le m).trans
      (mul_le_mul hfold (pow_le_pow_left₀ hlm hl 2) (sq_nonneg _) (by positivity))
  have hn' : (n:ℝ) ≤ 16*weight m := (Nat.cast_le.mpr hnm).trans hm
  unfold rich
  linarith only [hn',hG,hs,hn0]

/-- A failed left-half count costs at least 1/16 of the short-window
    square budget. Use the pointwise implication at m, never an
    eventual hypothesis chosen separately for each j. -/
theorem conclude (loss : ℕ → ℝ)
    (havg : Ev fun n =>
      (∑ j ∈ range n.sqrt, loss (n+2*j)^2) ≤ (n.sqrt:ℝ)/log n)
    (hpoint : Ev fun m => loss m ≤ 1/4 → (m:ℝ) ≤ 16*weight m) :
    Ev fun n => (((Ico 1 n.sqrt).filter fun j => ¬ rich n j).card:ℝ) * log n ≤
      16*(n.sqrt:ℝ) := by
  obtain ⟨N,hN,hn⟩ := havg
  obtain ⟨M,_,hm⟩ := hpoint
  obtain ⟨K,hk⟩ := eventually_atTop.mp endpoint_slack
  refine ⟨N+M+K,by omega,?_⟩
  intro n h he
  have hn' : N ≤ n := by omega
  have hn40 := hN.trans hn'
  have hl : 0 < log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  let B := (Ico 1 n.sqrt).filter fun j => ¬ rich n j
  have hb : B ⊆ range n.sqrt := fun _ hj => mem_range.mpr (mem_Ico.mp (mem_filter.mp hj).1).2
  have charge (j) (hj : j ∈ B) : 1 ≤ 16*loss (n+2*j)^2 := by
    have hg : 1/4 < loss (n+2*j) := by
      by_contra! hlow
      have ht := hm (n+2*j) (by omega) (he.add (even_two_mul j)) hlow
      exact (mem_filter.mp hj).2 (rich_of_weight hn40 (mem_range.mp (hb hj)) (hk n (by omega)) ht)
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) hg.le 2]
  have hcount : (B.card:ℝ) ≤ 16*(∑ j ∈ range n.sqrt, loss (n+2*j)^2) := by
    calc
      _ = ∑ _j ∈ B, (1:ℝ) := by simp
      _ ≤ ∑ j ∈ B, 16*loss (n+2*j)^2 := sum_le_sum charge
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ => sq_nonneg _)) (by norm_num)
  exact (mul_le_mul_of_nonneg_right hcount hl.le).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hl).mp (hn n hn' he)) (by norm_num))


/-- Same moving cutoff as AtgShortLossLogSaving. -/
def major (n : ℕ) (t : ℝ) : Prop :=
  ∃ q ∈ Icc 1 ⌊log n ^ 2⌋₊, ∃ b ∈ range (q+1),
    |q*t - (b:ℝ)| ≤ log n ^ 2 / n

def cutArc (n : ℕ) : ℝ :=
  ∫ t in AtgWheel.r₀ n..(1/4:ℝ),
    @ite ℝ (major n t) (Classical.propDecidable _) 0
      (AtgWheel.J n AtgWheel.err AtgWheel.err t)

def loss (n : ℕ) := max (0:ℝ) (-cutArc n / (n:ℝ))

def mixedBound := Ev fun n =>
  |∫ t in (0:ℝ)..(1/4:ℝ), AtgWheel.J n AtgWheel.model AtgWheel.err t| ≤ (1/10000:ℝ)*n

def originBound := Ev fun n =>
  |∫ t in (0:ℝ)..AtgWheel.r₀ n, AtgWheel.J n AtgWheel.err AtgWheel.err t| ≤ (1/10000:ℝ)*n

def majorBound := Ev fun n =>
  -(8/100:ℝ)*n ≤ AtgWheel.arc n AtgWheel.err AtgWheel.err - cutArc n

def shortBound := Ev fun n =>
  (∑ j ∈ range n.sqrt, loss (n+2*j)^2) ≤ (n.sqrt:ℝ)/log n

open AtgWheel intervalIntegral in
theorem prime_diagonal (n : ℕ) (hn : 6 ≤ n) (he : Even n) :
    (∫ t in (0:ℝ)..1/4, J n pr pr t) =
    (∑ x ∈ (Icc 3 (n-3)).filter (fun x => x.Prime ∧ (n-x).Prime),
      Real.log x * Real.log ((n-x : ℕ) : ℝ)) / 4 := by
  classical
  simp_rw [expand]
  have u (x y : ℕ) : Continuous fun t => pr x * pr y * Real.cos (freq n x y*t) := by fun_prop
  rw [integral_finsetSum (fun x _ =>
    (continuous_finsetSum _ (fun y _ => u x y)).intervalIntegrable _ _),
    Finset.sum_filter, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro x hx
  have hx' := mem_Icc.mp hx
  have hi : n-x ∈ Icc 3 (n-3) := mem_Icc.mpr (by omega)
  rw [integral_finsetSum (fun y _ => (u x y).intervalIntegrable _ _)]
  rw [Finset.sum_eq_single_of_mem (n-x) hi]
  · have hf : freq n x (n-x) = 0 := by
      unfold freq
      rw [Nat.cast_sub (by omega : x ≤ n)]
      ring
    simp only [hf, zero_mul, Real.cos_zero, mul_one, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, pr]
    by_cases hp : x.Prime <;> by_cases hq : (n-x).Prime <;> simp [hp, hq]
    ring
  · intro y hy hne
    by_cases xp : x.Prime
    · by_cases yp : y.Prime
      · have nz : (x:ℝ)+y-n ≠ 0 := by
          intro hz
          have h : x+y=n := by exact_mod_cast (sub_eq_zero.mp hz)
          omega
        have fq : freq n x y ≠ 0 := mul_ne_zero (by positivity) nz
        have xo := (mem_Icc.mp hx).1
        have yo := (mem_Icc.mp hy).1
        obtain ⟨i,hi⟩ := xp.odd_of_ne_two (by omega)
        obtain ⟨j,hj⟩ := yp.odd_of_ne_two (by omega)
        obtain ⟨k,hk⟩ := he
        have e : freq n x y * (1/4) = ((((i:ℤ)+j+1-k:ℤ):ℝ))*π := by
          unfold freq
          rw [hi,hj,hk]
          push_cast
          ring
        rw [integral_const_mul,integral_comp_mul_left Real.cos fq,integral_cos,e,
          Real.sin_int_mul_pi,mul_zero,Real.sin_zero,sub_zero,smul_zero,mul_zero]
      · simp [pr,yp]
    · simp [pr,xp]


/-- The sign condition is required only at the individual m being tested.
    It is placed after the eventual quantifiers. -/
theorem pointwise (hx : mixedBound) (hy : originBound) (hz : majorBound) :
    Ev fun m => loss m ≤ 1/4 → (m:ℝ) ≤ 16*weight m := by
  obtain ⟨N1,hN1_40,hN1⟩ := hx
  obtain ⟨N2,_,hN2⟩ := hy
  obtain ⟨N3,_,hN3⟩ := hz
  refine ⟨N1+N2+N3,by omega,?_⟩
  intro n hn heven hsmall
  have hn1 : N1 ≤ n := by omega
  have hn2 : N2 ≤ n := by omega
  have hn3 : N3 ≤ n := by omega
  have hn40 : 40003 ≤ n := hN1_40.trans hn1
  have hn_r : (40003:ℝ) ≤ n := by exact_mod_cast hn40
  have hpos : (0:ℝ) < n := by linarith only [hn_r]
  have hcut_n : -(1/4:ℝ)*n ≤ cutArc n := by
    have hu : -cutArc n / (n:ℝ) ≤ 1/4 := (le_max_right _ _).trans hsmall
    linarith only [(div_le_iff₀ hpos).mp hu]
  have hfull_me : |∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.model AtgWheel.err t| ≤
      (1 / 10000 : ℝ) * (n : ℝ) :=
    hN1 n hn1 heven
  have horig_ee : |∫ t in (0 : ℝ)..AtgWheel.r₀ n, AtgWheel.J n AtgWheel.err AtgWheel.err t| ≤
      (1 / 10000 : ℝ) * (n : ℝ) :=
    hN2 n hn2 heven
  have hres_maj : -(8 / 100 : ℝ) * (n : ℝ) ≤ AtgWheel.arc n AtgWheel.err AtgWheel.err - cutArc n :=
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

  have hcount : (∫ t in (0:ℝ)..(1/4:ℝ), AtgWheel.J n AtgWheel.pr AtgWheel.pr t) =
      weight n / 4 := prime_diagonal n (by omega) heven
  linarith only [hn_r,hfull_mm,(abs_le.mp hfull_me).1,(abs_le.mp horig_ee).1,
    hres_maj,hcut_n,hfull_split,hee_split,hcount]

theorem via_estimates (hs : shortBound) (hx : mixedBound) (hy : originBound) (hz : majorBound) :
    Ev fun n => (((Ico 1 n.sqrt).filter fun j => ¬ rich n j).card:ℝ) * log n ≤
      16*(n.sqrt:ℝ) :=
  conclude loss hs (pointwise hx hy hz)

end
end AtgFocusPoor

theorem Conjectures.Local.FocusFromPublished : (
(by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let l (n : ℕ) := Real.log n
  let pr (x : ℕ) := if x.Prime then l x else 0
  let model (x : ℕ) : ℝ := if Nat.Coprime x 30 then 15/4 else 0
  let err (x : ℕ) := pr x - model x
  let wave (n : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℂ :=
    ∑ x ∈ Finset.Icc 3 (n-3), (f x:ℂ) * Complex.exp (2*Real.pi*Complex.I*x*t)
  let J (n : ℕ) (f g : ℕ → ℝ) (t : ℝ) :=
    (wave n f t * wave n g t * Complex.exp (-2*Real.pi*Complex.I*n*t)).re
  let r₀ (n : ℕ) : ℝ := 1/(6*(n:ℝ))
  let arc (n : ℕ) (f g : ℕ → ℝ) := ∫ t in r₀ n..(1/4:ℝ), J n f g t
  let full (n : ℕ) (f g : ℕ → ℝ) := ∫ t in (0:ℝ)..(1/4:ℝ), J n f g t
  exact ∀ ε : ℝ, 0 < ε → Ev fun n => |full n model err| ≤ ε*n) →
(by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let l (n : ℕ) := Real.log n
  let pr (x : ℕ) := if x.Prime then l x else 0
  let model (x : ℕ) : ℝ := if Nat.Coprime x 30 then 15/4 else 0
  let err (x : ℕ) := pr x - model x
  let wave (n : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℂ :=
    ∑ x ∈ Finset.Icc 3 (n-3), (f x:ℂ) * Complex.exp (2*Real.pi*Complex.I*x*t)
  let J (n : ℕ) (f g : ℕ → ℝ) (t : ℝ) :=
    (wave n f t * wave n g t * Complex.exp (-2*Real.pi*Complex.I*n*t)).re
  let r₀ (n : ℕ) : ℝ := 1/(6*(n:ℝ))
  let arc (n : ℕ) (f g : ℕ → ℝ) := ∫ t in r₀ n..(1/4:ℝ), J n f g t
  let full (n : ℕ) (f g : ℕ → ℝ) := ∫ t in (0:ℝ)..(1/4:ℝ), J n f g t
  exact ∀ ε : ℝ, 0 < ε → Ev fun n => |(∫ t in (0:ℝ)..r₀ n, J n err err t)| ≤ ε*n) →
(by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let l (n : ℕ) := Real.log n
  let pr (x : ℕ) := if x.Prime then l x else 0
  let model (x : ℕ) : ℝ := if Nat.Coprime x 30 then 15/4 else 0
  let err (x : ℕ) := pr x - model x
  let wave (n : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℂ :=
    ∑ x ∈ Finset.Icc 3 (n-3), (f x:ℂ) * Complex.exp (2*Real.pi*Complex.I*x*t)
  let J (n : ℕ) (f g : ℕ → ℝ) (t : ℝ) :=
    (wave n f t * wave n g t * Complex.exp (-2*Real.pi*Complex.I*n*t)).re
  let r₀ (n : ℕ) : ℝ := 1/(6*(n:ℝ))
  let arc (n : ℕ) (f g : ℕ → ℝ) := ∫ t in r₀ n..(1/4:ℝ), J n f g t
  let major (n : ℕ) (t : ℝ) := ∃ q ∈ Finset.Icc 1 (⌊l n ^ 2⌋₊), ∃ b ∈ Finset.range (q+1),
    |q*t - (b:ℝ)| ≤ l n ^ 2 / n
  let minor (n : ℕ) (t : ℝ) := @ite ℝ (major n t) (Classical.propDecidable _) 0 (J n err err t)
  let cutArc (n : ℕ) := ∫ t in r₀ n..(1/4:ℝ), minor n t
  exact Ev fun n => -(8/100:ℝ)*n ≤ arc n err err - cutArc n) →
(by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let l (n : ℕ) := Real.log n
  let pr (x : ℕ) := if x.Prime then l x else 0
  let model (x : ℕ) : ℝ := if Nat.Coprime x 30 then 15/4 else 0
  let err (x : ℕ) := pr x - model x
  let wave (n : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℂ :=
    ∑ x ∈ Finset.Icc 3 (n-3), (f x:ℂ) * Complex.exp (2*Real.pi*Complex.I*x*t)
  let J (n : ℕ) (f g : ℕ → ℝ) (t : ℝ) :=
    (wave n f t * wave n g t * Complex.exp (-2*Real.pi*Complex.I*n*t)).re
  let r₀ (n : ℕ) : ℝ := 1/(6*(n:ℝ))
  let arc (n : ℕ) (f g : ℕ → ℝ) := ∫ t in r₀ n..(1/4:ℝ), J n f g t
  let major (n : ℕ) (t : ℝ) := ∃ q ∈ Finset.Icc 1 (⌊l n ^ 2⌋₊), ∃ b ∈ Finset.range (q+1),
    |q*t - (b:ℝ)| ≤ l n ^ 2 / n
  let minor (n : ℕ) (t : ℝ) := @ite ℝ (major n t) (Classical.propDecidable _) 0 (J n err err t)
  let cutArc (n : ℕ) := ∫ t in r₀ n..(1/4:ℝ), minor n t
  let L (m : ℕ) := max (0:ℝ) (-(cutArc m)/(m:ℝ))
  let H (n : ℕ) := Nat.sqrt n
  exact Ev fun n => (∑ j ∈ Finset.range (H n), (L (n+2*j))^2) ≤ (H n:ℝ) / l n) →
(by
  classical
  let Ev (P : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → P n
  let H (n : ℕ) := Nat.sqrt n
  let l (n : ℕ) := Real.log n
  let S (n : ℕ) := (Finset.Icc 3 (n-3)).filter fun x => x.Prime ∧ (n-x).Prime
  let W (n : ℕ) := Finset.Ico 1 (H n)
  let A (n j : ℕ) := (Finset.Icc 3 (n/2)).filter fun x => x.Prime ∧ (n+2*j-x).Prime
  let rich (n j : ℕ) := (n:ℝ) ≤ 1000 * ((A n j).card:ℝ) * l n ^ 2
  exact Ev fun n => (((W n).filter fun j => ¬ rich n j).card:ℝ) * l n ≤ 16 * (H n:ℝ))) := by
  intro input1 input2 input3 input4
  classical
  exact AtgFocusPoor.via_estimates input4
    (input1 (1/10000) (by norm_num))
    (input2 (1/10000) (by norm_num))
    input3
