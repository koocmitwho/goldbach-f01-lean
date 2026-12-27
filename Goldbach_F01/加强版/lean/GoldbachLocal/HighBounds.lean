import GoldbachLocal.PiecePrice
import GoldbachLocal.HighScales

-- SPDX-License-Identifier: Apache-2.0
namespace GoldbachLocal.High
open GoldbachLocal.Adaptive Finset MeasureTheory Real Filter
open scoped Classical
noncomputable section

/-- The support of the mask includes either sign of the normalized
    quarter-arc coefficient. -/
def rare (D : ℕ → ℝ) (n W : ℕ) :=
  (range W).filter fun j => ((n+2*j:ℕ):ℝ) ≤ 128*|D (n+2*j)|

lemma pay_large {n x y z : ℝ} (hx : n ≤ 128*x)
    (hy : x ≤ y + (n/512)) (hz : y ≤ z + (n/512)) : n/512 + n/512 ≤ z := by
  linarith only [hx,hy,hz]

lemma pay_split {n x y : ℝ} (hn : 0 < n) (hy : 0 ≤ y)
    (k : ℕ) (h : n/512 + n/512 ≤ x+y) :
    1 ≤ (512/n)^2*x^2 + (512/n)^(k*2)*y^(k*2) := by
  have ht (a : ℝ) (ha : n/512 ≤ a) : 1 ≤ 512/n*a := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hn]
    linarith only [ha]
  rcases le_total (n/512) x with he|he
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [← mul_pow]
    exact one_le_pow₀ (ht x he)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [← mul_pow]
    exact one_le_pow₀ (ht y (by linarith only [h,he]))

lemma even_subsum {n W : ℕ} (f : ℕ → ℝ) (hf : ∀ h, 0 ≤ f h)
    (s : Finset ℕ) (hs : s ⊆ range W) :
    (∑ j ∈ s, f (n+2*j)) ≤ ∑ m ∈ Icc n (n+2*W), f m := by
  refine sum_le_sum_of_injOn (fun j => n+2*j) ?_ ?_ (fun _ _ => le_rfl) (fun m _ _ => hf m)
  · intro i _ j _ h
    dsimp at h
    omega
  · intro m hm
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    have := mem_range.mp (hs hj)
    exact mem_Icc.mpr ⟨by omega,by omega⟩

lemma lag_subsum {W : ℕ} (f : ℕ → ℝ) (hf : ∀ h, 0 ≤ f h)
    (s : Finset ℕ) (hs : s ⊆ range W) :
    (∑ j ∈ s, f (2*j)) ≤ ∑ h ∈ range (2*W+1), f h := by
  refine sum_le_sum_of_injOn (fun j => 2*j) ?_ ?_ (fun _ _ => le_rfl) (fun m _ _ => hf m)
  · intro i _ j _ h
    dsimp at h
    omega
  · intro m hm
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    have := mem_range.mp (hs hj)
    exact mem_range.mpr (by omega)

theorem count_rare {n W k : ℕ} (hn : 0 < (n:ℝ)) (D : ℕ → ℝ)
    (F P : ℕ → ℂ)
    (h : ∀ j ∈ rare D n W, 1 ≤ (512/(n:ℝ))^2*‖F (n+2*j)‖^2 +
      (512/(n:ℝ))^(k*2)*‖P (2*j)‖^(k*2))
    {A B : ℝ} (hF : (∑ m ∈ Icc n (n+2*W), ‖F m‖^2) ≤ A)
    (hP : (∑ h ∈ range (2*W+1), ‖P h‖^(k*2)) ≤ B) :
    ((rare D n W).card:ℝ) ≤ (512/(n:ℝ))^2*A + (512/(n:ℝ))^(k*2)*B := by
  have he := (sum_le_sum h)
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,← mul_sum,← mul_sum] at he
  refine he.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  · exact (even_subsum (fun m => ‖F m‖^2) (fun _ => sq_nonneg _) _ (filter_subset _ _)).trans hF
  · exact (lag_subsum (fun m => ‖P m‖^(k*2)) (fun _ => by positivity) _ (filter_subset _ _)).trans hP

lemma high_cost {n H L T : ℝ} (k : ℕ) (hk : 2 ≤ k)
    (hn : 0 < n) (hh : 1 ≤ H) (hl : 1 ≤ L) (ht : 1 ≤ T) (hroom : 10^18*T^4 ≤ L) :
    (512/n)^2 * (8*H*localBound n L T (L^k)*(48*n*L)) +
      (512/n)^(k*2) * (8*(H+1)*price n L T^(k*2)*L^2) ≤ 17*H/L^k := by
  have hl' : 0 < L := zero_lt_one.trans_le hl
  have ht' : 0 < T := zero_lt_one.trans_le ht
  have hh' : 0 < H := zero_lt_one.trans_le hh
  have h₁ : (512/n)^2 * (8*H*localBound n L T (L^k)*(48*n*L)) ≤ H/L^k := by
    unfold localBound
    field_simp
    linarith only [hroom,show 0 ≤ T^4 by positivity]
  have hsmall : 512/n * price n L T ≤ 1/L := by
    unfold price
    field_simp
    linarith only [hroom,show 0 ≤ T^4 by positivity]
  have hfactor : (1/L)^(k*2)*L^2 ≤ 1/L^k := by
    rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
    exact pow_le_pow_right₀ hl (by omega)
  have h₂ : (512/n)^(k*2) * (8*(H+1)*price n L T^(k*2)*L^2) ≤ 16*H/L^k := by
    calc
      _ = 8*(H+1)*((512/n*price n L T)^(k*2)*L^2) := by ring
      _ ≤ 8*(H+1)*((1/L)^(k*2)*L^2) := by
        have hp : 0 ≤ price n L T := by unfold price; positivity
        gcongr
      _ ≤ 16*H*(1/L^k) :=
        mul_le_mul (by linarith only [hh]) hfactor (by positivity) (by positivity)
      _ = _ := by ring
  exact (add_le_add h₁ h₂).trans_eq (by ring)

lemma phase_room {n H L R : ℝ} (hn : 0 < n) (hh : 1 ≤ H) (hl : 1 ≤ L)
    (hr : 0 < R) (h : 200000*H*R*L^3 ≤ n) :
    radius n L R < 1/(4*H) ∧ radius n L R ≤ 1/4 ∧
    8*H*radius n L R*(48*n*L) ≤ n/512 := by
  have hl' := zero_lt_one.trans_le hl
  have hh' := zero_lt_one.trans_le hh
  have h1 : radius n L R < 1/(4*H) := by
    unfold radius
    field_simp
    have h3 : L^2 ≤ L^3 := pow_le_pow_right₀ hl (by decide)
    linarith only [h,mul_le_mul_of_nonneg_left h3 (show 0 ≤ H*R by positivity),
      show 0 < H*R*L^2 by positivity]
  refine ⟨h1,h1.le.trans (one_div_le_one_div_of_le (by norm_num) (by linarith)),?_⟩
  unfold radius
  field_simp
  linarith only [h,show 0 ≤ H*R*L^3 by positivity]

theorem rare_bound (n W k : ℕ) (L T : ℝ) (D : ℕ → ℝ)
    (hn : 0 < (n:ℝ)) (hw : 1 ≤ W) (hk : 2 ≤ k) (hL : 4^15 ≤ L)
    (ht : 1 ≤ T) (htL : log L = T) (hR : 60 ≤ L^k)
    (hroom : 10^18*T^4 ≤ L)
    (hshift : 200000*((2*W:ℕ):ℝ)*L^k*L^3 ≤ n)
    (hm : ⌊L^k⌋₊^(k*2) ≤ 2*(2*W+1))
    (hdiv : ∀ d ∈ Icc 1 (⌊L^k⌋₊^(k*2)), (d.divisors.card:ℝ)^(k*2) ≤ L)
    (hlog : 1+log ((⌊L^k⌋₊^(k*2):ℕ):ℝ) ≤ L)
    {f : ℝ → ℂ} (hf : Continuous f) (hp : Function.Periodic f 1)
    {U : Set ℝ} (hU : MeasurableSet U) (hu : U ⊆ Set.Ioc (0:ℝ) (1/4))
    (hcap : ∀ t ∈ U, ‖f t‖ ≤ height n L T)
    (hglobal : (∫ t, ‖f t‖^2 ∂unitVol) ≤ 48*n*L)
    (hwin : spectralCap n (2*W) L T (L^k) f U)
    (hd : ∀ m, n ≤ m → m ≤ n+2*W → |D m| ≤ ‖four U f m‖ + (n:ℝ)/512) :
    ((rare D n W).card:ℝ) ≤ 34*W/L^k := by
  let H := 2*W
  let R := L^k
  let τ := radius n L R
  let Q := ⌊R⌋₊
  let V := retain R τ
  let F := four (U ∩ V) f
  let P := coeff Q (centers U τ f n)
  have hH : 1 ≤ H := by unfold H; omega
  have hh : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hl : 1 ≤ L := by linarith only [hL]
  have hl0 : 0 < L := zero_lt_one.trans_le hl
  have ht0 : 0 < T := zero_lt_one.trans_le ht
  have hr : 0 < R := by unfold R; positivity
  have hu0 : 0 ≤ τ := by unfold τ radius; positivity
  obtain ⟨hτ,ht4,herr⟩ := phase_room hn hh hl hr hshift
  have hF : (∑ m ∈ Icc n (n+H), ‖F m‖^2) ≤
      8*(H:ℝ)*localBound n L T R*(48*n*L) := by
    have hS : MeasurableSet (U ∩ V) := hU.inter (retain_meas _ _)
    exact window_on_layer hS (Set.inter_subset_left.trans hu) hf hp n H hH
      (by unfold localBound; positivity) (by positivity) ((restricted_global hf _).trans hglobal)
      (hwin R (by linarith only [hR]) le_rfl _ hS Set.inter_subset_left Set.inter_subset_right)
  have hP : (∑ h ∈ range (H+1), ‖P h‖^(k*2)) ≤
      8*((H:ℝ)+1)*price n L T^(k*2)*L^2 :=
    grid_moment Q H k _ _ _ (by unfold price; positivity) hl0.le hm hdiv hlog
      (center_bound hn hL ht htL hR hτ hf hU hu hcap hwin)
  have hpoint (j) (hj : j ∈ rare D n W) :
      1 ≤ (512/(n:ℝ))^2*‖F (n+2*j)‖^2 + (512/(n:ℝ))^(k*2)*‖P (2*j)‖^(k*2) := by
    obtain ⟨hjm,hbig⟩ := mem_filter.mp hj
    have hj' := mem_range.mp hjm
    have hjH : 2*j ≤ H := by unfold H; omega
    let m := n+2*j
    have hn' : (n:ℝ) ≤ (m:ℝ) := Nat.cast_le.mpr (Nat.le_add_right n _)
    have hh' : ‖four U f m - F m - P (2*j)‖ ≤ (n:ℝ)/512 :=
      (combined_variation hu hU hf n (2*j) H hjH R ht4 hu0).trans
        ((mul_le_mul_of_nonneg_left hglobal (by positivity)).trans herr)
    have hv : ‖four U f m‖ ≤ ‖F m‖ + ‖P (2*j)‖ + (n:ℝ)/512 := by
      have h₁ := norm_le_norm_sub_add (four U f m) (F m)
      have h₂ := norm_le_norm_sub_add (four U f m - F m) (P (2*j))
      linarith only [h₁,h₂,hh']
    have hx : (n:ℝ) ≤ 128*|D m| := hn'.trans hbig
    exact pay_split hn (norm_nonneg _) k
      (pay_large hx (hd m (Nat.le_add_right _ _) (by unfold m; omega)) hv)
  refine (count_rare hn D F P hpoint hF hP).trans ?_
  refine (high_cost k hk hn hh hl ht hroom).trans_eq ?_
  unfold H
  push_cast
  ring

end
end GoldbachLocal.High
