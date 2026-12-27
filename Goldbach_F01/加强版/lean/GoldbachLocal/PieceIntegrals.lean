import GoldbachLocal.Pieces

-- SPDX-License-Identifier: Apache-2.0
namespace GoldbachLocal.High
open GoldbachLocal.Adaptive Finset Real MeasureTheory Filter
open scoped Classical
noncomputable section

lemma integrable_unit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : Continuous f) : Integrable f unitVol :=
  (hf.intervalIntegrable (μ := volume) 0 1).1

def signal (f : ℝ → ℂ) (m : ℕ) (t : ℝ) := f t ^ 2 * phase (-(m:ℝ)*t)

lemma signal_cont {f : ℝ → ℂ} (hf : Continuous f) (m : ℕ) : Continuous (signal f m) := by
  unfold signal phase
  fun_prop

lemma four_on {S : Set ℝ} (hS : MeasurableSet S) (f : ℝ → ℂ) (m : ℕ) :
    four S f m = ∫ t in S, signal f m t ∂unitVol :=
  integral_indicator hS

lemma mass_on {S : Set ℝ} (hS : MeasurableSet S) (f : ℝ → ℂ) :
    localMass S f = ∫ t in S, ‖f t‖^2 ∂unitVol :=
  integral_indicator hS

lemma phase_unit (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma phase_small (x y : ℝ) : ‖phase x - phase y‖ ≤ 8*|x-y| := by
  have hv : ‖phase (x-y) - 1‖ ≤ ‖(2*Real.pi*(x-y):ℝ)‖ := by
    unfold phase
    rw [mul_comm _ Complex.I]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)] at hv
  have he : phase x-phase y = (phase (x-y)-1)*phase y := by
    rw [sub_mul,one_mul,← phase_add,sub_add_cancel]
  rw [he,norm_mul,phase_unit,mul_one]
  exact hv.trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _))

lemma four_paid {S : Set ℝ} {f : ℝ → ℂ} (hf : Continuous f) (hS : MeasurableSet S) (m : ℕ) :
    ‖four S f m‖ ≤ localMass S f := by
  rw [four_on hS,mass_on hS]
  refine norm_integral_le_of_norm_le (integrable_unit (hf.norm.pow 2)).integrableOn ?_
  exact Eventually.of_forall fun t => by
    simp only [signal,norm_mul,norm_pow,phase_unit,mul_one,le_refl]

theorem phase_variation {S : Set ℝ} {f : ℝ → ℂ} (hf : Continuous f) (hS : MeasurableSet S)
    {τ c : ℝ} (hc : ∀ t ∈ S, |t-c| ≤ τ) (n h H : ℕ) (hh : h ≤ H) :
    ‖four S f (n+h) - four S f n * phase (-(h:ℝ)*c)‖ ≤
      8*(H:ℝ)*τ * localMass S f := by
  have hi (m : ℕ) : IntegrableOn (signal f m) S unitVol :=
    (integrable_unit (signal_cont hf m)).integrableOn
  have hi' : IntegrableOn (fun t => ‖f t‖^2) S unitVol :=
    (integrable_unit (hf.norm.pow 2)).integrableOn
  have hj : IntegrableOn (fun t => 8*(H:ℝ)*τ * ‖f t‖^2) S unitVol :=
    Integrable.const_mul hi' _
  rw [four_on hS,four_on hS,mass_on hS,← integral_mul_const,← integral_const_mul,
    ← integral_sub (hi _) ((hi _).mul_const _)]
  refine norm_integral_le_of_norm_le hj ?_
  filter_upwards [ae_restrict_mem hS] with t ht
  have he : signal f (n+h) t - signal f n t * phase (-(h:ℝ)*c) =
      f t^2 * phase (-(n:ℝ)*t) * (phase (-(h:ℝ)*t) - phase (-(h:ℝ)*c)) := by
    unfold signal
    rw [mul_sub]
    push_cast
    rw [show -((n:ℝ)+h)*t = -(n:ℝ)*t + -(h:ℝ)*t by ring, phase_add]
    ring
  rw [he,norm_mul,norm_mul,norm_pow,phase_unit,mul_one,mul_comm (‖f t‖^2)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  refine (phase_small _ _).trans ?_
  rw [← mul_sub,abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg h),← mul_assoc]
  exact mul_le_mul (by exact_mod_cast Nat.mul_le_mul_left 8 hh) (hc t ht)
    (abs_nonneg _) (by positivity)

def centers (U : Set ℝ) (τ : ℝ) (f : ℝ → ℂ) (n : ℕ) (i : Label) :=
  four (piece U τ i) f n

theorem combined_variation {U : Set ℝ} (hu : U ⊆ Set.Ioc (0:ℝ) (1/4)) (hU : MeasurableSet U)
    {f : ℝ → ℂ} (hf : Continuous f) (n h H : ℕ) (hh : h ≤ H) (r : ℝ)
    {τ : ℝ} (ht : τ ≤ 1/4) (ht0 : 0 ≤ τ) :
    ‖four U f (n+h) - four (U ∩ retain r τ) f (n+h) -
      coeff ⌊r⌋₊ (centers U τ f n) h‖ ≤
      8*(H:ℝ)*τ * (∫ t, ‖f t‖^2 ∂unitVol) := by
  let P := piece U τ
  let I := grid ⌊r⌋₊
  have hP : ∀ i, MeasurableSet (P i) := piece_meas hU τ
  have hm := retain_meas r τ
  have hdis : Set.PairwiseDisjoint (↑I) P := disjoint_pieces _ _ ht
  have he : four U f (n+h) - four (U ∩ retain r τ) f (n+h) =
      ∑ i ∈ I, four (P i) f (n+h) := by
    have int := integrable_unit (signal_cont hf (n+h))
    rw [four_on hU,four_on (hU.inter hm),← integral_inter_add_sdiff hm (int.integrableOn (s:=U)),
      add_sub_cancel_left,piece_cover hu r τ ht]
    rw [integral_biUnion_finset I (fun i _ => hP i) hdis (fun _ _ => int.integrableOn)]
    exact sum_congr rfl fun i _ => (four_on (hP i) _ _).symm
  have hsum : (∑ i ∈ I, localMass (P i) f) ≤ ∫ t, ‖f t‖^2 ∂unitVol := by
    have int : Integrable (fun t => ‖f t‖^2) unitVol := integrable_unit (hf.norm.pow 2)
    refine le_trans ?_ (restricted_global hf (U \ retain r τ))
    rw [mass_on (hU.diff hm),piece_cover hu r τ ht,
      integral_biUnion_finset I (fun i _ => hP i) hdis (fun _ _ => int.integrableOn)]
    exact le_of_eq (sum_congr rfl fun i _ => mass_on (hP i) f)
  unfold coeff
  rw [he]
  change ‖(∑ i ∈ I, four (P i) f (n+h)) -
    ∑ i ∈ I, four (P i) f n * phase (-(h:ℝ)*(i.2/(i.1:ℝ)))‖ ≤ _
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 8*(H:ℝ)*τ))
  rw [mul_sum]
  refine sum_le_sum fun i hi => phase_variation hf (hP i) ?_ _ _ _ hh
  exact fun _ h => tent_distance (in_grid hi).1 h.1.2

theorem mass_from_interval {S : Set ℝ} (hs : S ⊆ Set.Ioc (0:ℝ) (1/4))
    {f : ℝ → ℂ} {H : ℕ} {M τ c : ℝ}
    (hτ : τ < 1/(4*(H:ℝ))) (hd : ∀ t ∈ S, |t-c| ≤ τ)
    (hw : windowInput S f H M) : localMass S f ≤ M := by
  let g := S.indicator fun t => ‖f t‖^2
  let d := 1/(4*(H:ℝ))
  have hd0 : 0 ≤ d := by unfold d; positivity
  have hn (t : ℝ) (ht : t ∉ Set.Ioc (0:ℝ) 1) : g t = 0 :=
    Set.indicator_of_notMem (fun e => ht ⟨(hs e).1,(hs e).2.trans (by norm_num)⟩) _
  have hf (t : ℝ) (ht : t ∉ Set.Ioc (c-d) (c+d)) : g t = 0 := by
    refine Set.indicator_of_notMem (fun h => ht ?_) _
    have h1 : |t-c| < d := (hd t h).trans_lt hτ
    exact ⟨by linarith [(abs_lt.mp h1).1],by linarith [(abs_lt.mp h1).2]⟩
  have hh := hw c
  rw [intervalIntegral.integral_of_le (show c-d ≤ c+d by linarith)] at hh
  change (∫ t in Set.Ioc (c-d) (c+d), g t) ≤ M at hh
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hf] at hh
  change (∫ t in Set.Ioc (0:ℝ) 1, g t) ≤ M
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero hn]

end
end GoldbachLocal.High
