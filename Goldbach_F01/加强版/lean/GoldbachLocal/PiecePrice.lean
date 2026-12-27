import GoldbachLocal.PieceIntegrals

-- SPDX-License-Identifier: Apache-2.0
/- Mass of one grouped rational arc. The factors T and L are loglog n
   and log n. No estimate of a signed Ramanujan sum is needed. -/
namespace GoldbachLocal.High
open GoldbachLocal.Adaptive Finset MeasureTheory
open scoped Classical
noncomputable section

def spectralCap (n H : ℕ) (L T R : ℝ) (f : ℝ → ℂ) (U : Set ℝ) : Prop :=
  ∀ a : ℝ, 30 ≤ a → a ≤ R → ∀ S : Set ℝ, MeasurableSet S → S ⊆ U →
    S ⊆ retain a (radius n L a) → windowInput S f H (localBound n L T a)

def price (n L T : ℝ) := 10^14 * n * T^4/L^2

lemma price_small {n L T : ℝ} (hn : 0 < n) (hl : 0 < L) (ht : 1 ≤ T) :
    localBound n L T 30 + massBound n L T 30 ≤ price n L T / 60 := by
  have hp := zero_lt_one.trans_le ht
  unfold localBound massBound price
  field_simp
  linarith only [ht]

lemma price_large {n L T q : ℝ} (hn : 0 < n) (hl : 0 < L) (ht : 0 < T) (hq : 0 < q) :
    localBound n L T (q/2) ≤ price n L T / q := by
  unfold localBound price
  field_simp
  norm_num

theorem center_bound {n H : ℕ} {L T R : ℝ} (hn : 0 < (n:ℝ)) (hL : 4^15 ≤ L)
    (ht : 1 ≤ T) (hlog : Real.log L = T) (hR : 60 ≤ R)
    (hτ : radius n L R < 1/(4*(H:ℝ)))
    {f : ℝ → ℂ} (hf : Continuous f) {U : Set ℝ}
    (hU : MeasurableSet U) (hu : U ⊆ Set.Ioc (0:ℝ) (1/4))
    (hcap : ∀ t ∈ U, ‖f t‖ ≤ height n L T)
    (hwin : spectralCap n H L T R f U)
    (i : Label) (hi : i ∈ grid ⌊R⌋₊) :
    ‖centers U (radius n L R) f n i‖ ≤ price n L T / (i.1:ℝ) := by
  let τ := radius n L R
  let S := piece U τ i
  have hS : MeasurableSet S := piece_meas hU τ i
  have hs : S ⊆ U := fun _ h => h.1.1
  obtain ⟨hq,hqr,_⟩ := in_grid hi
  have hq0 : (0:ℝ) < i.1 := by exact_mod_cast hq
  have hqR : (i.1:ℝ) ≤ R := (Nat.cast_le.mpr hqr).trans (Nat.floor_le (by linarith only [hR]))
  have hd (t) (h : t ∈ S) : |t-(i.2:ℝ)/i.1| ≤ τ := tent_distance hq h.1.2
  have hl : 0 < L := by linarith only [hL]
  have ht' : 0 < T := by linarith only [ht]
  refine (four_paid hf hS n).trans ?_
  by_cases h60 : (60:ℝ) ≤ i.1
  · let a := (i.1:ℝ)/2
    have ha : 30 ≤ a := by unfold a; linarith only [h60]
    have har : a ≤ R := by unfold a; linarith only [hqR,hR]
    have hlow : a ≤ ((i.1-1:ℕ):ℝ) := by
      unfold a
      rw [Nat.cast_sub hq,Nat.cast_one]
      linarith only [h60]
    have hsub : S ⊆ retain a (radius n L a) :=
      piece_retains hlow (by unfold τ radius; gcongr)
    exact (mass_from_interval (hs.trans hu) hτ hd (hwin a ha har S hS hs hsub)).trans
      (price_large hn hl ht' hq0)
  · let V := retain 30 (radius n L 30)
    have hV : MeasurableSet V := retain_meas _ _
    have hm : localMass (S ∩ V) f ≤ localBound n L T 30 := by
      have hp : S ∩ V ⊆ U := Set.inter_subset_left.trans hs
      exact mass_from_interval (hp.trans hu) hτ (fun t h => hd t h.1)
        (hwin 30 le_rfl (by linarith only [hR]) _ (hS.inter hV) hp Set.inter_subset_right)
    have hr3 : 30 ≤ L^3 :=
      le_trans (by norm_num : (30:ℝ) ≤ (4^15)^3) (pow_le_pow_left₀ (by norm_num) hL 3)
    have ha : unitVol.real (S \ V) ≤ 16*radius n L 30*T :=
      removed_area (by norm_num) (by unfold radius; positivity) ht hlog hr3 S
    have hb : localMass (S \ V) f ≤ massBound n L T 30 := by
      refine (restricted_energy (hS.diff hV) (fun t hx => hcap t (hs hx.1))).trans ?_
      exact (mul_le_mul_of_nonneg_right ha (sq_nonneg _)).trans
        (mass_bound hn hl ht' (by norm_num))
    have he : localMass S f = localMass (S ∩ V) f + localMass (S \ V) f := by
      rw [mass_on hS,mass_on (hS.inter hV),mass_on (hS.diff hV)]
      exact (integral_inter_add_sdiff hV (integrable_unit (hf.norm.pow 2)).integrableOn).symm
    rw [he]
    exact ((add_le_add hm hb).trans (price_small hn hl ht)).trans
      (div_le_div_of_nonneg_left (by unfold price; positivity) hq0 (not_le.mp h60).le)

end
end GoldbachLocal.High
