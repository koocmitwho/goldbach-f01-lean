import GoldbachLocal.HighBounds

-- SPDX-License-Identifier: Apache-2.0
namespace GoldbachLocal.High
open Finset Filter Real MeasureTheory GoldbachLocal.Adaptive
noncomputable section

def DeepInput (d : ℝ) (k : ℕ) : Prop :=
  ∃ (B c : ℝ) (N : ℕ), 0 < B ∧ 0 < c ∧ ∀ X H : ℕ, N ≤ X → 4 ≤ X →
    (X:ℝ)^d ≤ H → H ≤ X →
    windowInput (dark X ⌊log X ^ B⌋₊) (primeSum X) H
      (c * X * log (X:ℝ) ^ (-((k+4:ℕ):ℝ)))

theorem endpoint_room {n L T : ℝ} (hn : 0 < n) (hl : 0 < L) (ht : 1 ≤ T)
    (hroom : 10^18*T^4 ≤ L) : 100000000000*n*T^2/L ≤ n/512 := by
  have h24 : T^2 ≤ T^4 := pow_le_pow_right₀ ht (by decide)
  field_simp
  linarith only [h24,hroom,sq_nonneg T]

theorem high_local_bound (k : ℕ) {n H X L T r : ℝ}
    (hn : 0 < n) (hL : 1 ≤ L) (hT : 1 ≤ T) (hr : 1 ≤ r) (hr3 : r ≤ L^k)
    (hh : L^(k+2) ≤ H) (hx : X ≤ 2*n) :
    3*(n/L^(k+2)) + 300*X/(2*H) + 50000000/(radius n L r/T^4)
      + 8*(height n L T)^2 * (radius n L r/T^4)/(r^2/T^4) ≤ localBound n L T r := by
  have hp : 0 < L := zero_lt_one.trans_le hL
  have ht : 0 < T := zero_lt_one.trans_le hT
  have ha : 0 < r := zero_lt_one.trans_le hr
  have ht4 : 1 ≤ T^4 := one_le_pow₀ hT
  let u := n*T^4/(L^2*r)
  have hu : 0 ≤ u := by unfold u; positivity
  have hA : n/L^(k+2) ≤ u := by
    apply div_le_div₀ (by positivity) (by simpa using mul_le_mul_of_nonneg_left ht4 hn.le)
      (by positivity)
    calc
      _ ≤ L^2 * L^k := by gcongr
      _ = _ := by ring
  have hB : 300*X/(2*H) ≤ 300*u := by
    calc
      _ ≤ 300*(2*n)/(2*L^(k+2)) := div_le_div₀ (by positivity) (by gcongr) (by positivity) (by gcongr)
      _ = 300*(n/L^(k+2)) := by field_simp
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

/-- A bound for every fixed moment order. The exceptional set is for
    the actual moving cutoff and includes both signs. -/
theorem exceptional_from_data {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (D : ℕ → ℝ) (hmove : GoldbachLocal.CutData D) (hg : geomRule)
    (hphi : ∀ q : ℕ, 1 ≤ q → (q:ℝ)/q.totient ≤ 1 + log q / log 2)
    (hT : ∀ X Q, MeasurableSet (dark X Q))
    (ha : WideInput) (hD : Subpower) (k : ℕ) (hk : 2 ≤ k) (hi : DeepInput d k) :
    ∀ᶠ n : ℕ in atTop, ∀ W, admissible d n W → W ≤ n.sqrt →
      ((rare D n W).card:ℝ) ≤ 34*W/(log (n:ℝ))^k := by
  obtain ⟨B,c,N,hB,hc,hi'⟩ := hi
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((ha B hB).and prDiff_bound)
  have tn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have tl := Real.tendsto_log_atTop.comp tn
  filter_upwards [hmove, wide_scales k B c d hB hc hd hd1, eventually_ge_atTop (N+K+40003),
    tl.eventually (batch_arithmetic hD k hk),fit_shifts k,
    tn.eventually (log_room 1 ((k*(k*2):ℕ):ℝ) d hd)]
    with n hmv hsc hn hbatch hfit hgrid
  intro W hW hsqrt
  let H := 2*W
  let X := n+H
  let L := log (n:ℝ)
  let T := log L
  let Q := ⌊log X ^ B⌋₊
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnX : n ≤ X := Nat.le_add_right _ _
  have hx : (0:ℝ) < X := hn0.trans_le (Nat.cast_le.mpr hnX)
  obtain ⟨hH,hX,hdist,hw,hQ,hsep,hsep',hL,htB,hbig,hh,hlast⟩ := hsc W hW
  have htB' : 10+4*B ≤ T := htB
  have ht : 1 ≤ T := by linarith only [htB',hB]
  have ht4 : 30 ≤ T^4 := by
    exact le_trans (by norm_num : (30:ℝ) ≤ 10^4)
      (pow_le_pow_left₀ (by norm_num) (show 10 ≤ T by linarith only [htB',hB]) 4)
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hd' : (X:ℝ)-n ≤ n/L^8 := by
    simpa only [X,Nat.cast_add,add_sub_cancel_left] using hdist
  obtain ⟨U,_,hU,hsU,_,_,_,hcap,hmod,hglobal,he⟩ := hmv X hnX hX hd'
  have hxlog : 1 ≤ log X := hL.trans (log_le_log hn0 (Nat.cast_le.mpr hnX))
  have hxlog' : 0 < log X := zero_lt_one.trans_le hxlog
  have hQ' : (Q:ℝ) ≤ log X ^ B := Nat.floor_le (by positivity)
  have hsq := uniform_ratio hn0 hnX hX hL hB htB hQ' hphi
  obtain ⟨hap,hpow⟩ := hK X (by omega)
  have hPP : windowInput (dark X Q) (primeSum X) H (n/L^(k+2)) := by
    intro u
    exact (hi' X H (by omega) (by omega) hw (Nat.le_add_left _ _) u).trans hlast
  have hz : Continuous (Z X) := by unfold Z wave; fun_prop
  have hwin : spectralCap n H L T (L^k) (Z X) U := by
    intro a ha2 ha3 S hS hs hsv
    have ha1 : 1 ≤ a := by linarith only [ha2]
    have hwid : 0 < radius n L a := by unfold radius; positivity
    have hf : freeArc S a (radius n L a) := fun t ht' => retain_clear _ _ t (hsv ht')
    have hloc := rescaled_energy hx hxlog hQ hQ' hH hsep hsep' ha2 hwid ht4 hS (hs.trans hsU) hf
      (fun t ht' => hcap t (hs ht')) hmod hpow hsq hg (hT X Q) hap hPP
    intro θ
    exact (hloc θ).trans (high_local_bound k hn0 hL ht ha1 ha3 hh (by exact_mod_cast hX))
  obtain ⟨_,hroom,hR,hdiv,hlog⟩ := hbatch
  have hW1 : 1 ≤ W := Nat.cast_pos.mp ((Real.rpow_pos_of_pos hn0 d).trans_le hW.1)
  have hmax : L^(k*(k*2)) ≤ (n:ℝ)^d := by
    simpa only [Real.rpow_natCast,one_mul] using hgrid
  have hQm : ⌊L^k⌋₊^(k*2) ≤ W :=
    Nat.cast_le.mp ((freq_count k hL).trans (hmax.trans hW.1))
  have hgrid' : ⌊L^k⌋₊^(k*2) ≤ 2*(2*W+1) := by omega
  refine rare_bound n W k L T D hn0 hW1 hk hbig ht rfl hR hroom (hfit W hsqrt) hgrid'
    hdiv hlog hz (Z_period X) hU hsU hcap hglobal hwin ?_
  intro m hnm hmx
  exact (he m hnm hmx).trans (add_le_add le_rfl (endpoint_room hn0 hl ht hroom))

end
end GoldbachLocal.High
