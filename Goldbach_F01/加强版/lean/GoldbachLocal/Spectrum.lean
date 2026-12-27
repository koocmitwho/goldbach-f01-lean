import GoldbachLocal.LocalParseval
import GoldbachLocal.ArcCore
import GoldbachLocal.LayerCost
import GoldbachLocal.Scales

-- SPDX-License-Identifier: Apache-2.0
/- A support-sensitive short moment. The normalized Fourier coefficients
   are those of the square, with the sign and frequency of the frozen task. -/
namespace GoldbachLocal
open MeasureTheory Real Filter Finset
open scoped Classical
noncomputable section

def unitVol : Measure ℝ := volume.restrict (Set.Ioc (0:ℝ) 1)
instance : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance

def localMass (S : Set ℝ) (f : ℝ → ℂ) :=
  ∫ t, S.indicator (fun u => ‖f u‖^2) t ∂unitVol

def moment (n H : ℕ) (f : ℝ → ℂ) (S : Set ℝ) :=
  ∑ m ∈ Icc n (n+H), ‖four S f m‖^2

theorem restricted_energy {f : ℝ → ℂ} {S : Set ℝ} {C : ℝ}
    (hS : MeasurableSet S) (hcap : ∀ t ∈ S, ‖f t‖ ≤ C) :
    localMass S f ≤ unitVol.real S * C^2 := by
  have hi : Integrable (S.indicator (fun _ : ℝ => C^2)) unitVol :=
    (integrable_const _).indicator hS
  unfold localMass
  refine (integral_mono_of_nonneg ?_ hi ?_).trans_eq ?_
  · exact Eventually.of_forall (Set.indicator_nonneg (fun _ _ => sq_nonneg _))
  · apply Eventually.of_forall
    intro t
    by_cases ht : t ∈ S
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
      exact pow_le_pow_left₀ (norm_nonneg _) (hcap t ht) 2
    · simp only [Set.indicator_of_notMem ht, le_refl]
  · rw [integral_indicator_const _ hS, smul_eq_mul]

theorem restricted_global {f : ℝ → ℂ} (hf : Continuous f) (S : Set ℝ) :
    localMass S f ≤ ∫ t, ‖f t‖^2 ∂unitVol := by
  have hi : Integrable (fun t => ‖f t‖^2) unitVol := by
    exact ((hf.norm.pow 2).intervalIntegrable (μ := volume) (0:ℝ) 1).1
  unfold localMass
  refine integral_mono_of_nonneg ?_ hi ?_
  · exact Eventually.of_forall (Set.indicator_nonneg (fun _ _ => sq_nonneg _))
  · exact Eventually.of_forall (fun t => by
      by_cases ht : t ∈ S
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht]
        exact sq_nonneg _)

theorem four_bound {f : ℝ → ℂ} {S : Set ℝ} {C : ℝ} (m : ℕ)
    (hS : MeasurableSet S) (hcap : ∀ t ∈ S, ‖f t‖ ≤ C) :
    ‖four S f m‖ ≤ unitVol.real S * C^2 := by
  have hi : Integrable (S.indicator (fun _ : ℝ => C^2)) unitVol :=
    (integrable_const _).indicator hS
  unfold four
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · apply Eventually.of_forall
    intro t
    by_cases ht : t ∈ S
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, norm_mul, norm_pow,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact pow_le_pow_left₀ (norm_nonneg _) (hcap t ht) 2
    · simp [ht]
  · rw [integral_indicator_const _ hS, smul_eq_mul]

theorem moment_split {f : ℝ → ℂ} (hf : Continuous f) (n H : ℕ)
    {S V : Set ℝ} (hS : MeasurableSet S) (hV : MeasurableSet V) :
    moment n H f S ≤ 2*moment n H f (S ∩ V) + 2*moment n H f (S \ V) := by
  unfold moment
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun m _ => ?_
  have ht : S \ V = S \ (S ∩ V) := by ext; simp
  have he : four (S \ V) f m = four S f m - four (S ∩ V) f m := by
    let F := fun (u : ℝ) => f u ^ 2 * Complex.exp
      (((2 * Real.pi * (-(m:ℝ)*u):ℝ):ℂ)*Complex.I)
    have hc : Continuous F := by unfold F; fun_prop
    have hi : Integrable F unitVol := by
      exact (hc.intervalIntegrable (μ := volume) (0:ℝ) 1).1
    rw [ht]
    unfold four
    simp_rw [Set.indicator_sdiff (Set.inter_subset_left : S ∩ V ⊆ S), Pi.sub_apply]
    exact integral_sub (hi.indicator hS) (hi.indicator (hS.inter hV))
  have hsum : four S f m = four (S ∩ V) f m + four (S \ V) f m := by
    rw [he]
    abel
  rw [hsum]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith only [sq_nonneg (‖four (S ∩ V) f m‖ - ‖four (S \ V) f m‖)]

/-- Only the cutoff cover, the pointwise cap, the Parseval input on
    every admissible piece, and the total energy enter the recursion. -/
theorem summed_layers {n H : ℕ} {L T : ℝ} (hn : 0 < (n:ℝ)) (hh : 1 ≤ H)
    (hl : 4^15 ≤ L) (ht : 1 ≤ T) {f : ℝ → ℂ} (hf : Continuous f)
    (hp : Function.Periodic f 1)
    {U : Set ℝ} (hU : MeasurableSet U) (hsU : U ⊆ Set.Ioc (0:ℝ) (1/4))
    (V : ℝ → Set ℝ) (hm : ∀ r, MeasurableSet (V r))
    (harea : ∀ r, 1 ≤ r → unitVol.real (U \ V r) ≤ 4*r^6*width n L r)
    (hcap : ∀ t ∈ U, ‖f t‖ ≤ height n L T)
    (hglobal : (∫ t, ‖f t‖^2 ∂unitVol) ≤ 48*n*L)
    (hwin : ∀ a, 2 ≤ a → a^3 ≤ L → ∀ S : Set ℝ, MeasurableSet S → S ⊆ U → S ⊆ V a →
      windowInput S f H (bandM n L T a)) :
    moment n H f U ≤ 3*10^22*(H:ℝ)*n^2*T^4/L^2 := by
  have hL : 0 < L := lt_of_lt_of_le (by norm_num) hl
  have hT : 0 < T := zero_lt_one.trans_le ht
  have ha (r : ℝ) (hr : 1 ≤ r) (S : Set ℝ) (hs : S ⊆ U \ V r) :
      unitVol.real S * (height n L T)^2 ≤ bandA n L T r := by
    rw [← mass_cost hn hL]
    exact mul_le_mul_of_nonneg_right ((measureReal_mono hs).trans (harea r hr)) (sq_nonneg _)
  refine at_full_scale (Nat.cast_nonneg H) hl ht U hU V (moment n H f) hm ?_ ?_ ?_ ?_
  · exact fun _ hS _ a _ _ => moment_split hf n H hS (hm a)
  · intro r hr _ S hS hs
    have hb : ∀ m, ‖four S f m‖ ≤ bandA n L T r :=
      fun m => (four_bound m hS (fun t ht' => hcap t (hs ht').1)).trans (ha r hr S hs)
    unfold moment
    refine (sum_le_sum (g := fun _ => (bandA n L T r)^2)
      (fun m _ => pow_le_pow_left₀ (norm_nonneg _) (hb m) 2)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact_mod_cast (show (Icc n (n+H)).card ≤ 2*H by rw [Nat.card_Icc]; omega)
  · intro a r ha2 ha3 hr _ S hS hs hsv
    have ha0 : 0 < a := by linarith only [ha2]
    have hr0 : 0 < r := zero_lt_one.trans_le hr
    have hs' : S ⊆ U := fun _ h => (hs h).1
    have hb := (restricted_energy hS (fun t ht' => hcap t (hs' ht'))).trans (ha r hr S hs)
    exact window_on_layer hS (hs'.trans hsU) hf hp n H hh
      (by unfold bandM; positivity) (by unfold bandA; positivity) hb
      (hwin a ha2 ha3 S hS hs' hsv)
  · intro r hr h3
    have hr0 : 0 < r := by linarith only [hr]
    exact window_on_layer (hU.inter (hm r)) (Set.inter_subset_left.trans hsU) hf hp n H hh
      (by unfold bandM; positivity) (by positivity) ((restricted_global hf _).trans hglobal)
      (hwin r hr h3.le _ (hU.inter (hm r)) Set.inter_subset_left Set.inter_subset_right)

/-- Hypotheses on the moving cut. No arithmetic assumption is hidden
    in this definition. The support cover may change with both n and X. -/
def CutData (D : ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ X : ℕ, n ≤ X → X ≤ 2*n → (X:ℝ)-n ≤ n/(log n)^8 →
    let L := log (n:ℝ)
    let T := log L
    ∃ (U : Set ℝ) (V : ℝ → Set ℝ),
      MeasurableSet U ∧ U ⊆ Set.Ioc (0:ℝ) (1/4) ∧ (∀ r, MeasurableSet (V r)) ∧
      (∀ r, 1 ≤ r → unitVol.real (U \ V r) ≤ 4*r^6*width n L r) ∧
      (∀ r, 2 ≤ r → lowFree (V r) r (width n L r)) ∧
      (∀ t ∈ U, ‖Z X t‖ ≤ height n L T) ∧ modelRule X ∧
      (∫ t, ‖Z X t‖^2 ∂unitVol) ≤ 48*n*L ∧
      (∀ m : ℕ, n ≤ m → m ≤ X →
         |D m| ≤ ‖four U (Z X) m‖ + 100000000000*n*T^2/L)

def IntervalInput (d : ℝ) : Prop :=
  ∃ (B c : ℝ) (N : ℕ), 0 < B ∧ 0 < c ∧ ∀ X H : ℕ, N ≤ X → 4 ≤ X →
    (X:ℝ)^d ≤ H → H ≤ X →
    windowInput (dark X ⌊log X ^ B⌋₊) (primeSum X) H (c * X * log (X:ℝ) ^ (-(5:ℝ)))

def WideInput : Prop :=
  ∀ B : ℝ, 0 < B → ∀ᶠ X : ℕ in atTop, wideApprox X ⌊log X ^ B⌋₊ B

/-- A moment on the actual (non-frozen) target-dependent integrals.
    The three sources of analytic input are displayed in the arguments. -/
theorem short_from_data {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (D : ℕ → ℝ) (hmove : CutData D) (hg : geomRule)
    (hsq : ∀ q : ℕ, 1 ≤ q → q ≤ 2*q.totient^2)
    (hT : ∀ X Q, MeasurableSet (dark X Q))
    (ha : WideInput) (hi : IntervalInput d) :
    ∀ᶠ n : ℕ in atTop, ∀ W, admissible d n W →
      (∑ j ∈ range W, (|D (n+2*j)|/((n+2*j:ℕ):ℝ))^2) ≤ (W:ℝ)*saving n := by
  obtain ⟨B,c,N,hB,hc,hi'⟩ := hi
  obtain ⟨k,hk⟩ := eventually_atTop.mp ((ha B hB).and prDiff_bound)
  filter_upwards [hmove, shorter_scales B c d hB hc hd hd1, eventually_ge_atTop (N+k+40003)]
    with n hmv hsc hn
  intro W hW
  let H := 2*W
  let X := n+H
  let L := log (n:ℝ)
  let T := log L
  let Q := ⌊log X ^ B⌋₊
  have hn' : 1 < n := by omega
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnX : n ≤ X := Nat.le_add_right _ _
  have hx : (0:ℝ) < X := hn0.trans_le (Nat.cast_le.mpr hnX)
  obtain ⟨hH,hX,hdist,hw,hQ,hsep,hsep',hL,ht,hbig,hh,hlast⟩ := hsc W hW
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hd' : (X:ℝ)-n ≤ n/L^8 := by
    simpa only [X,Nat.cast_add,add_sub_cancel_left] using hdist
  obtain ⟨U,V,hU,hsU,hm,harea,hfree,hcap,hmod,hglobal,he⟩ := hmv X hnX hX hd'
  have hxlog : 1 ≤ log X := hL.trans (log_le_log hn0 (Nat.cast_le.mpr hnX))
  have hxlog' : 0 < log X := zero_lt_one.trans_le hxlog
  have hQ' : (Q:ℝ) ≤ log X ^ B := Nat.floor_le (by positivity)
  obtain ⟨hap,hpow⟩ := hk X (by omega)
  have hPP : windowInput (dark X Q) (primeSum X) H (n/L^3) := by
    intro u
    exact (hi' X H (by omega) (by omega) hw (Nat.le_add_left _ _) u).trans hlast
  have hz : Continuous (Z X) := by unfold Z wave; fun_prop
  have hwin : ∀ a, 2 ≤ a → a^3 ≤ L → ∀ S : Set ℝ, MeasurableSet S → S ⊆ U → S ⊆ V a →
      windowInput S (Z X) H (bandM n L T a) := by
    intro a ha2 ha3 S hS hs hsv
    have ha1 : 1 ≤ a := by linarith only [ha2]
    have hwid : 0 < width n L a := by unfold width; positivity
    have hf : lowFree S a (width n L a) := fun t ht' => hfree a ha2 t (hsv ht')
    have hloc := local_energy hx hxlog hQ hQ' hH hsep hsep' ha2 hwid hS (hs.trans hsU) hf
      (fun t ht' => hcap t (hs ht')) hmod hpow hsq hg (hT X Q) hap hPP
    intro θ
    exact (hloc θ).trans (layer_local_cost hn0 hL ht ha1 ha3 hh (by exact_mod_cast hX))
  have hs := summed_layers hn0 hH hbig ht hz (Z_period X) hU hsU V hm harea hcap hglobal hwin
  exact whole_window hn' D (four U (Z X)) _ _ _ he hs
    (layer_total_cost (Nat.cast_nonneg H) hl)

end
end GoldbachLocal
