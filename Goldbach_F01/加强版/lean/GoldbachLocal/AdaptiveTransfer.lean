import GoldbachLocal.AdaptiveMoment

-- SPDX-License-Identifier: Apache-2.0
namespace GoldbachLocal.Adaptive
open Real Finset MeasureTheory Filter
noncomputable section
/-- Hypotheses on the moving cut. No arithmetic assumption is hidden
    in this definition. The support cover may change with both n and X. -/
def CutData (D : ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ X : ℕ, n ≤ X → X ≤ 2*n → (X:ℝ)-n ≤ n/(log n)^8 →
    let L := log (n:ℝ)
    let T := log L
    ∃ (U : Set ℝ) (V : ℝ → Set ℝ),
      MeasurableSet U ∧ U ⊆ Set.Ioc (0:ℝ) (1/4) ∧ (∀ r, MeasurableSet (V r)) ∧
      (∀ r, 1 ≤ r → r ≤ L^3 → unitVol.real (U \ V r) ≤ 16*radius n L r*T) ∧
      (∀ r, 30 ≤ r → freeArc (V r) r (radius n L r)) ∧
      (∀ t ∈ U, ‖Z X t‖ ≤ height n L T) ∧ modelRule X ∧
      (∫ t, ‖Z X t‖^2 ∂unitVol) ≤ 48*n*L ∧
      (∀ m : ℕ, n ≤ m → m ≤ X →
         |D m| ≤ ‖four U (Z X) m‖ + 100000000000*n*T^2/L^2)

def IntervalInput (d : ℝ) : Prop :=
  ∃ (B c : ℝ) (N : ℕ), 0 < B ∧ 0 < c ∧ ∀ X H : ℕ, N ≤ X → 4 ≤ X →
    (X:ℝ)^d ≤ H → H ≤ X →
    windowInput (dark X ⌊log X ^ B⌋₊) (primeSum X) H (c * X * log (X:ℝ) ^ (-(7:ℝ)))


/-- A moment on the actual (non-frozen) target-dependent integrals.
    The three sources of analytic input are displayed in the arguments. -/
theorem short_from_data {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (D : ℕ → ℝ) (hmove : CutData D) (hg : geomRule)
    (hphi : ∀ q : ℕ, 1 ≤ q → (q:ℝ)/q.totient ≤ 1 + log q / log 2)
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
  obtain ⟨hH,hX,hdist,hw,hQ,hsep,hsep',hL,htB,hbig,hh,hlast⟩ := hsc W hW
  have htB' : 10+4*B ≤ T := htB
  have ht : 1 ≤ T := by linarith only [htB',hB]
  have ht4 : 30 ≤ T^4 := by
    exact le_trans (by norm_num : (30:ℝ) ≤ 10^4)
      (pow_le_pow_left₀ (by norm_num) (show 10 ≤ T by linarith only [htB',hB]) 4)
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hd' : (X:ℝ)-n ≤ n/L^8 := by
    simpa only [X,Nat.cast_add,add_sub_cancel_left] using hdist
  obtain ⟨U,V,hU,hsU,hm,harea,hfree,hcap,hmod,hglobal,he⟩ := hmv X hnX hX hd'
  have hxlog : 1 ≤ log X := hL.trans (log_le_log hn0 (Nat.cast_le.mpr hnX))
  have hxlog' : 0 < log X := zero_lt_one.trans_le hxlog
  have hQ' : (Q:ℝ) ≤ log X ^ B := Nat.floor_le (by positivity)
  have hsq := uniform_ratio hn0 hnX hX hL hB htB hQ' hphi
  obtain ⟨hap,hpow⟩ := hk X (by omega)
  have hPP : windowInput (dark X Q) (primeSum X) H (n/L^5) := by
    intro u
    exact (hi' X H (by omega) (by omega) hw (Nat.le_add_left _ _) u).trans hlast
  have hz : Continuous (Z X) := by unfold Z wave; fun_prop
  have hwin : ∀ a, 30 ≤ a → a ≤ L^3 → ∀ S : Set ℝ, MeasurableSet S → S ⊆ U → S ⊆ V a →
      windowInput S (Z X) H (localBound n L T a) := by
    intro a ha2 ha3 S hS hs hsv
    have ha1 : 1 ≤ a := by linarith only [ha2]
    have hwid : 0 < radius n L a := by unfold radius; positivity
    have hf : freeArc S a (radius n L a) := fun t ht' => hfree a ha2 t (hsv ht')
    have hloc := rescaled_energy hx hxlog hQ hQ' hH hsep hsep' ha2 hwid ht4 hS (hs.trans hsU) hf
      (fun t ht' => hcap t (hs ht')) hmod hpow hsq hg (hT X Q) hap hPP
    intro θ
    exact (hloc θ).trans (local_bound hn0 hL ht ha1 ha3 hh (by exact_mod_cast hX))
  have hs := summed hn0 hH hbig ht rfl hz (Z_period X) hU hsU V hm harea hcap hglobal hwin
  exact whole_window hn' D (four U (Z X)) _ _ _ he hs
    (total_cost hn0 (by exact_mod_cast hH : 0 < (H:ℝ)) hl ht)

end
end GoldbachLocal.Adaptive
