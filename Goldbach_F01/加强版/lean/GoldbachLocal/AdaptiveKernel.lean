import GoldbachLocal.ArcCore

-- SPDX-License-Identifier: Apache-2.0
/- The local Lebesgue estimate adapts AtgShortLossLogSaving.lean,
   lines 143–316 and 653–704 (goldbach-proofs 1b5567f69ed87a0a024d48b93b45e278238026ad).
   The power-six threshold is replaced by an independent real cutoff. -/

section
namespace GoldbachLocal.Adaptive
open Finset Real MeasureTheory
open scoped Classical
noncomputable section

/-- Away from a small rational the kernel contributes at most a constant times
1/τ in total, since q ≤ 2 φ(q)². -/
private lemma wing_charge {u q φ τ c t : ℝ}
    (hq : 0 < q) (hφ : 0 < φ) (ht : 0 < τ) (hr : q ≤ 2*φ^2)
    (hu : 0 ≤ u) (hu' : u * |t-c| * φ ≤ 2) (hf : τ/q ≤ |t-c|) :
    u^2 ≤ (32/τ) * pole (τ/q) c t := by
  have hd := div_pos ht hq
  have pp := pole_nonneg hd c t
  have h := pole_far hd hf
  rw [div_div_eq_mul_div] at h
  have b := pow_le_pow_left₀ (show 0 ≤ u * |t-c| * φ by positivity) hu' 2
  have p : 0 < |t-c| := hd.trans_le hf
  apply le_of_mul_le_mul_right _ (show 0 < |t-c|^2 * φ^2 by positivity)
  calc
    _ ≤ 4 := by linarith only [b]
    _ ≤ 4 * (4*q/τ * pole (τ/q) c t * |t-c|^2) := by linarith only [h]
    _ = (16/τ * pole (τ/q) c t * |t-c|^2)*q := by ring
    _ ≤ (16/τ * pole (τ/q) c t * |t-c|^2)*(2*φ^2) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = _ := by ring

private def modelKernel (τ t : ℝ) :=
  ∑ b ∈ range 31, pole (τ/30) ((b:ℝ)/30) t

private lemma model_charge {m τ t : ℝ} (hm : 0 ≤ m) (ht : 0 < τ)
    (h : ∃ b ∈ range 31, τ < |30*t - (b:ℝ)| ∧ m * |30*t - (b:ℝ)| ≤ 240) :
    m^2 ≤ 230400/τ * modelKernel τ t := by
  obtain ⟨b,hb,hb',hu⟩ := h
  have eq : |30*t - (b:ℝ)| = 30 * |t - b/30| := by
    rw [show 30*t - (b:ℝ) = 30 * (t-b/30) by ring,abs_mul]
    norm_num
  rw [eq] at hb' hu
  have hd : 0 < τ/30 := by positivity
  have hp := pole_far hd (show τ/30 ≤ |t - b/30| by linarith)
  have hsum : pole (τ/30) ((b:ℝ)/30) t ≤ modelKernel τ t :=
    single_le_sum (f := fun i : ℕ => pole (τ/30) ((i:ℝ)/30) t)
      (fun i _ => pole_nonneg hd _ _) hb
  have hu' : m * |t-b/30| ≤ 8 := by linarith
  have pos : 0 < |t-b/30| := by linarith
  apply le_of_mul_le_mul_right _ (show 0 < |t-b/30|^2 by positivity)
  calc
    _ ≤ 64 := by
      rw [← mul_pow]
      exact (pow_le_pow_left₀ (by positivity) hu' 2).trans (by norm_num)
    _ ≤ 64 * (4/(τ/30) * pole (τ/30) ((b:ℝ)/30) t * |t-b/30|^2) := by
      linarith only [hp]
    _ = 7680 / τ * pole (τ/30) ((b:ℝ)/30) t * |t-b/30|^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul
      (div_le_div_of_nonneg_right (by norm_num) ht.le) hsum
      (pole_nonneg hd _ _) (by positivity)) (sq_nonneg _)

private def charge (τ R C : ℝ) := 96/τ + 4*C^2*τ/R

private lemma point_charge {z p m X C τ R q φ c t : ℝ} {deep : Prop} [Decidable deep]
    (hx : 0 ≤ X) (ht : 0 < τ) (hr : 0 < R) (hq : 0 < q) (hφ : 0 < φ)
    (hratio : q ≤ 2*φ^2)
    (hz : 0 ≤ z) (hp : 0 ≤ p) (hm : 0 ≤ m)
    (hcap : z ≤ C) (htri : z ≤ p + m + 10 * √X)
    (hmodel : ∃ b ∈ range 31, τ < |30*t - (b:ℝ)| ∧ m * |30*t - (b:ℝ)| ≤ 240)
    (hsmall : ¬deep → q ≤ R → τ/q < |t-c|)
    (hwing : ¬deep → τ/q < |t-c| → p * |t-c| * φ ≤ 2) :
    z^2 ≤ 3 * (if deep then p^2 else 0) + 300*X +
        691200/τ * modelKernel τ t + charge τ R C * pole (τ/q) c t := by
  have hd := div_pos ht hq
  have pq := pole_nonneg hd c t
  have hmodel' := model_charge hm ht hmodel
  have htri' : z^2 ≤ 3*p^2 + 3*m^2 + 300*X := by
    nlinarith only [pow_le_pow_left₀ hz htri 2, sq_nonneg (p-m),
      sq_nonneg (p-10*√X),sq_nonneg (m-10*√X),Real.sq_sqrt hx]
  have hpos : 0 ≤ 4*C^2*τ/R*pole (τ/q) c t := by positivity
  have hpos' : 0 ≤ 96/τ*pole (τ/q) c t := by positivity
  unfold charge
  rw [show (691200:ℝ)/τ = 3 * (230400/τ) by ring]
  by_cases h : deep
  · rw [ite_eq_left h]
    linarith only [hmodel',htri',hpos,hpos']
  rw [ite_eq_right h]
  by_cases out : τ/q < |t-c|
  · have w := wing_charge hq hφ ht hratio hp (hwing h out) out.le
    rw [show (96:ℝ)/τ = 3 * (32/τ) by ring]
    linarith only [hmodel',htri',hpos,w]
  have hq' : R < q := lt_of_not_ge (out ∘ hsmall h)
  have i := pole_near hd (le_of_not_gt out)
  have near : z^2 ≤ 4*C^2*τ/R * pole (τ/q) c t := by
    calc
      z^2 ≤ C^2 := pow_le_pow_left₀ hz hcap 2
      _ ≤ C^2 * (4*(τ/q)*pole (τ/q) c t) := le_mul_of_one_le_right (sq_nonneg _) i
      _ = 4*C^2*τ/q * pole (τ/q) c t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hq'.le) pq
  linarith only [near,hpos',hmodel',sq_nonneg m,hx]

end
end GoldbachLocal.Adaptive
end

section
namespace GoldbachLocal.Adaptive
open Finset Real MeasureTheory intervalIntegral
open scoped Classical
noncomputable section

private lemma localized {Z P : ℝ → ℂ} {S T : Set ℝ} {F : ℝ → ℝ}
    {X R τ C q φ c H θ A : ℝ} (hp : Continuous P) (hz : Continuous Z)
    (hs : MeasurableSet S) (ht : MeasurableSet T)
    (hx : 0 ≤ X) (hr : 0 < R) (hd : 0 < τ) (hq : 0 < q)
    (hφ : 0 < φ) (hratio : q ≤ 2*φ^2) (hh : 0 < H)
    (hPP : (∫ t in (θ-1/(4*H))..(θ+1/(4*H)), if t ∈ T then ‖P t‖^2 else 0) ≤ A)
    (hcap : ∀ t ∈ S, ‖Z t‖ ≤ C)
    (htri : ∀ t ∈ S, ‖Z t‖ ≤ ‖P t‖ + |F t| + 10 * √X)
    (hmodel : ∀ t ∈ S, ∃ b ∈ range 31, τ < |30*t - (b:ℝ)| ∧ |F t| * |30*t - (b:ℝ)| ≤ 240)
    (hsmall : ∀ t ∈ S, t ∉ T → q ≤ R → τ/q < |t-c|)
    (hwing : ∀ t ∈ Set.Icc (θ-1/(4*H)) (θ+1/(4*H)), t ∈ S → t ∉ T →
      τ/q < |t-c| → ‖P t‖ * |t-c| * φ ≤ 2) :
    (∫ t in (θ-1/(4*H))..(θ+1/(4*H)), if t ∈ S then ‖Z t‖^2 else 0) ≤
    3*A + 300*X/(2*H) + 50000000/τ + 8*C^2*τ/R := by
  let a := θ-1/(4*H)
  let b := θ+1/(4*H)
  have hab : a ≤ b := by unfold a b; linarith [show 0 < 1/(4*H) by positivity]
  have hd' : 0 < τ/30 := by positivity
  have hq' : 0 < τ/q := by positivity
  have hch : 0 ≤ charge τ R C := by unfold charge; positivity
  have zz : IntervalIntegrable (fun t => if t ∈ S then ‖Z t‖^2 else (0:ℝ)) volume a b :=
    intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp
      ((hz.norm.pow 2).intervalIntegrable a b (μ:=volume))).indicator hs)
  have pp : IntervalIntegrable (fun t => if t ∈ T then ‖P t‖^2 else (0:ℝ)) volume a b :=
    intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp
      ((hp.norm.pow 2).intervalIntegrable a b (μ:=volume))).indicator ht)
  have mk : Continuous (modelKernel τ) :=
    continuous_finsetSum _ (fun i _ => pole_cont hd' ((i:ℝ)/30))
  have mki := mk.intervalIntegrable a b (μ:=volume)
  have pi' := (pole_cont hq' c).intervalIntegrable a b (μ:=volume)
  have mkb : (∫ t in a..b, modelKernel τ t) ≤ 62 := by
    unfold modelKernel
    rw [integral_finsetSum (s:=range 31) (fun (i : ℕ) _ => (pole_cont hd' ((i:ℝ)/30)).intervalIntegrable _ _)]
    refine le_trans (sum_le_sum (g:=fun _ => (2:ℝ)) fun i _ => pole_mass hd' _ _ _ hab) ?_
    norm_num
  have main := ((pp.const_mul 3).add (intervalIntegrable_const (c:=300*X))).add
    (mki.const_mul (691200/τ))
  refine (intervalIntegral.integral_mono_on hab zz
    (main.add (pi'.const_mul (charge τ R C))) ?_).trans ?_
  swap
  · rw [intervalIntegral.integral_add main (pi'.const_mul _),
      intervalIntegral.integral_add ((pp.const_mul 3).add intervalIntegrable_const) (mki.const_mul _),
      intervalIntegral.integral_add (pp.const_mul 3) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    simp only [intervalIntegral.integral_const_mul]
    have hba : (b-a)*(300*X) = 300*X/(2*H) := by unfold a b; ring
    rw [hba]
    have h1 := mul_le_mul_of_nonneg_left mkb (by positivity : (0:ℝ) ≤ 691200/τ)
    have h2 := mul_le_mul_of_nonneg_left (pole_mass hq' c a b hab) hch
    change (∫ t in a..b, if t ∈ T then ‖P t‖^2 else 0) ≤ A at hPP
    unfold charge at h2 ⊢
    simp only [div_eq_mul_inv] at h1 h2 hPP ⊢
    linarith only [h1,h2,hPP,inv_pos.mpr hd]
  · intro t hi
    by_cases h : t ∈ S
    · rw [ite_eq_left h]
      exact point_charge (deep:=t ∈ T) hx hd hr hq hφ hratio
        (norm_nonneg _) (norm_nonneg _) (abs_nonneg _) (hcap t h) (htri t h)
        (hmodel t h) (hsmall t h) (hwing t hi h)
    · have hmod : 0 ≤ modelKernel τ t := sum_nonneg fun _ _ => pole_nonneg hd' _ _
      have hpole := pole_nonneg hq' c t
      rw [ite_eq_right h]
      split <;> positivity
end
end GoldbachLocal.Adaptive
end

namespace GoldbachLocal.Adaptive
open Finset Real MeasureTheory
open scoped Classical
noncomputable section

def freeArc (S : Set ℝ) (r τ : ℝ) : Prop :=
  ∀ t ∈ S, ∀ (q a : ℕ), 1 ≤ q → (q:ℝ) ≤ r → a ≤ q → τ/q < |q*t-(a:ℝ)|

/-- Replace the effective denominator by q²/T⁴. This lets a cutoff
    of width τ/q² at a/q pay for the q/φ(q) ratio without losing an
    entire power of the denominator. -/
theorem rescaled_energy {X Q H : ℕ} {B r τ C A T : ℝ} {S : Set ℝ}
    (hx : (0:ℝ) < X) (hlog : 1 ≤ log X)
    (hQ : 1 ≤ Q) (hQ' : (Q:ℝ) ≤ log X ^ B) (hH : 1 ≤ H)
    (hsep : 100*(Q:ℝ)^2 ≤ H) (hsep' : 100*(Q:ℝ)^3 ≤ X)
    (hr : 30 ≤ r) (ht : 0 < τ) (hlarge : 30 ≤ T^4)
    (hS : MeasurableSet S) (hS' : S ⊆ Set.Ioc (0:ℝ) (1/4)) (hfree : freeArc S r τ)
    (hcap : ∀ t ∈ S, ‖Z X t‖ ≤ C)
    (hmodel : modelRule X) (hpow : ∀ t, ‖prDiff X t‖ ≤ 10 * √X)
    (hsq : ∀ q : ℕ, 1 ≤ q → q ≤ Q → (q:ℝ)/q.totient ≤ T^2) (hg : geomRule)
    (hT : MeasurableSet (dark X Q)) (hap : wideApprox X Q B)
    (hPP : windowInput (dark X Q) (primeSum X) H A) :
    windowInput S (Z X) H
      (3*A + 300*X/(2*(H:ℝ)) + 50000000/(τ/T^4) + 8*C^2*(τ/T^4)/(r^2/T^4)) := by
  intro θ
  obtain ⟨q,a,hq,hqq,ha,hcop,unique⟩ := center hx hQ hH hsep hsep' θ
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hp : (0:ℝ) < q.totient := by exact_mod_cast (Nat.totient_pos.mpr hq)
  have ht4 : 0 < T^4 := by linarith only [hlarge]
  have hrt : 0 < r := by linarith only [hr]
  have hratio : (q:ℝ)^2/T^4 ≤ 2*(q.totient:ℝ)^2 := by
    have hu := (div_le_iff₀ hp).mp (hsq q hq hqq)
    have hv := pow_le_pow_left₀ hqr.le hu 2
    rw [div_le_iff₀ ht4]
    linarith only [hv, mul_nonneg (sq_nonneg (q.totient:ℝ)) ht4.le]
  have hww : Continuous (Z X) := by unfold Z wave; fun_prop
  have hpr : Continuous (primeSum X) := by unfold primeSum; fun_prop
  refine localized (F:=fun t => ‖wave X model t‖) (c:=(a:ℝ)/q)
    hpr hww hS hT hx.le (by positivity) (div_pos ht ht4)
    (div_pos (pow_pos hqr 2) ht4) hp hratio
    (by exact_mod_cast hH : (0:ℝ) < H) (hPP θ) hcap
    (fun t _ => triangle hpow t) ?_ ?_ ?_
  · intro t ht'
    obtain ⟨b,hb,hb'⟩ := hmodel t (hS' ht')
    have hv := hfree t ht' 30 b (by decide) (by norm_num; exact hr)
      (by have := mem_range.mp hb; omega)
    norm_num only [Nat.cast_ofNat] at hv
    exact ⟨b,hb,(div_le_div_of_nonneg_left ht.le (by norm_num) hlarge).trans_lt hv,hb'⟩
  · intro t ht' _ hle
    have hs : (q:ℝ)^2 ≤ r^2 := (div_le_div_iff_of_pos_right ht4).mp hle
    have u := hfree t ht' q a hq (by nlinarith only [hs,hqr,hrt]) ha
    have eq : |(q:ℝ)*t-(a:ℝ)| = |t-(a:ℝ)/q| * q := by
      rw [show (q:ℝ)*t-(a:ℝ)=(t-(a:ℝ)/q)*q by field_simp, abs_mul, abs_of_pos hqr]
    have htn : T ≠ 0 := fun he => by rw [he] at ht4; norm_num at ht4
    rw [show τ/T^4 / ((q:ℝ)^2/T^4) = τ/q/q by field_simp [htn], div_lt_iff₀ hqr, ← eq]
    exact u
  · intro t hi ht' hdeep hf
    have member : ∃ (v : ℕ) (b : ℤ), 1 ≤ v ∧ (v:ℝ) ≤ Q ∧ b.natAbs.Coprime v ∧
        |t-(b:ℝ)/v| ≤ (Q:ℝ)/X := Set.notMem_compl_iff.mp hdeep
    have close := unique t hi (hS' ht') member
    have qone : (1:ℝ) ≤ Q := by exact_mod_cast hQ
    have closest : |t-(a:ℝ)/q| ≤ 1/2 := by
      refine close.trans ((div_le_iff₀ hx).mpr ?_)
      have := le_self_pow₀ qone (show 3 ≠ 0 by decide)
      linarith only [this,qone,hsep']
    have pos : 0 < |t-(a:ℝ)/q| := lt_trans (by positivity) hf
    have approx := hap q a hq hqq hcop _ close
    rw [show (a:ℝ)/q+(t-(a:ℝ)/q)=t by ring] at approx
    exact wing hlog hx hQ' hq hqq pos closest close (hg X _ pos closest) approx

end
end GoldbachLocal.Adaptive
