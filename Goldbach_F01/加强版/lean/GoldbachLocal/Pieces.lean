import GoldbachLocal.AdaptiveArea
import GoldbachLocal.RationalGram

-- SPDX-License-Identifier: Apache-2.0
/- Disjoint measurable pieces indexed by the least denominator. No
   coprimality assumption on the fraction is needed. -/
namespace GoldbachLocal.High
open GoldbachLocal.Adaptive Finset MeasureTheory
open scoped Classical
noncomputable section

def piece (U : Set ℝ) (τ : ℝ) (i : Label) :=
  (U ∩ tent i.1 i.2 τ) \ fringe ((i.1 - 1:ℕ):ℝ) τ

lemma piece_meas {U : Set ℝ} (hU : MeasurableSet U) (τ : ℝ) (i : Label) :
    MeasurableSet (piece U τ i) := by
  have h := (retain_meas ((i.1-1:ℕ):ℝ) τ).compl
  rw [retain, compl_compl] at h
  exact (hU.inter (tent_meas _ _ _)).diff h

lemma limb {t r τ : ℝ} :
    t ∈ fringe r τ ↔ ∃ q : ℕ, 1 ≤ q ∧ q ≤ ⌊r⌋₊ ∧ ∃ a : ℕ, a ≤ q ∧ t ∈ tent q a τ := by
  simp only [fringe,Set.mem_iUnion,mem_Icc,mem_range,Nat.lt_succ_iff,exists_prop,and_assoc]

lemma in_grid {Q : ℕ} {i : Label} (hi : i ∈ grid Q) : 1 ≤ i.1 ∧ i.1 ≤ Q ∧ i.2 < i.1 := by
  simpa only [grid, mem_sigma, mem_Icc, mem_range,and_assoc] using hi

lemma tent_bound {q a : ℕ} {t τ : ℝ} (hq : 1 ≤ q) (ht : t ∈ tent q a τ) :
    |q*t-(a:ℝ)| ≤ τ := by
  have h1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hp := zero_lt_one.trans_le h1
  have he := (le_div_iff₀ hp).mp (show |q*t-(a:ℝ)| ≤ τ/q from ht)
  exact (le_mul_of_one_le_right (abs_nonneg _) h1).trans he

lemma tent_distance {q a : ℕ} {t τ : ℝ} (hq : 1 ≤ q) (ht : t ∈ tent q a τ) :
    |t-(a:ℝ)/q| ≤ τ := by
  have h1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hp := zero_lt_one.trans_le h1
  have he := tent_bound hq ht
  rw [show (q:ℝ)*t-a=(t-(a:ℝ)/q)*q by field_simp,abs_mul,abs_of_pos hp] at he
  exact (le_mul_of_one_le_right (abs_nonneg _) h1).trans he

lemma piece_cover {U : Set ℝ} (hu : U ⊆ Set.Ioc (0:ℝ) (1/4)) (r τ : ℝ) (ht : τ ≤ 1/4) :
    U \ retain r τ = ⋃ i ∈ grid ⌊r⌋₊, piece U τ i := by
  ext t
  constructor
  · rintro ⟨htu,hx⟩
    have hx' : t ∈ fringe r τ := Set.notMem_compl_iff.mp hx
    have hex := limb.mp hx'
    let q := Nat.find hex
    obtain ⟨hq,hqr,a,hqa,hat⟩ := Nat.find_spec hex
    have hq' : a < q := by
      change a ≤ q at hqa
      by_contra! h
      have he : a = q := by omega
      have hv := tent_bound hq hat
      have ht' := (hu htu).2
      have hp : (1:ℝ) ≤ q := by exact_mod_cast hq
      change |(q:ℝ)*t-(a:ℝ)| ≤ τ at hv
      rw [he] at hv
      nlinarith only [(abs_le.mp hv).1,ht,ht',hp]
    refine Set.mem_iUnion₂.mpr ⟨⟨q,a⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨hq,hqr⟩,mem_range.mpr hq'⟩,
      ⟨htu,hat⟩,?_⟩
    intro hlow
    obtain ⟨p,hp,hpq,b,hb,hbt⟩ := limb.mp hlow
    change p ≤ ⌊((q-1:ℕ):ℝ)⌋₊ at hpq
    rw [Nat.floor_natCast] at hpq
    have hpq' : p < q := by unfold q at *; omega
    exact Nat.find_min hex hpq' ⟨hp,hpq'.le.trans hqr,b,hb,hbt⟩
  · intro hx
    obtain ⟨i,hi,hp⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨hq,hqr,hqa⟩ := in_grid hi
    exact ⟨hp.1.1,fun hn => hn (limb.mpr ⟨i.1,hq,hqr,i.2,hqa.le,hp.1.2⟩)⟩

lemma first_denom {Q : ℕ} {U : Set ℝ} {t τ : ℝ} {i j : Label}
    (hj : j ∈ grid Q) (hi : t ∈ piece U τ i) (hj' : t ∈ piece U τ j) : i.1 ≤ j.1 := by
  obtain ⟨hq,_,ha⟩ := in_grid hj
  by_contra! h
  apply hi.2
  exact limb.mpr ⟨j.1,hq,by rw [Nat.floor_natCast]; omega,j.2,ha.le,hj'.1.2⟩

theorem disjoint_pieces (Q : ℕ) (U : Set ℝ) {τ : ℝ} (ht : τ ≤ 1/4) :
    Set.PairwiseDisjoint (↑(grid Q)) (piece U τ) := by
  rintro ⟨q,a⟩ hi ⟨p,b⟩ hj hne
  apply Set.disjoint_left.mpr
  intro t h1 h2
  have he : q = p := Nat.le_antisymm (first_denom hj h1 h2) (first_denom hi h2 h1)
  subst p
  have ha : |(q:ℝ)*t-a| ≤ τ := tent_bound (in_grid hi).1 h1.1.2
  have hb : |(q:ℝ)*t-b| ≤ τ := tent_bound (in_grid hj).1 h2.1.2
  rcases lt_trichotomy a b with hab|hab|hab
  · have h : (a:ℝ)+1 ≤ b := by exact_mod_cast hab
    linarith only [h,ht,(abs_le.mp ha).2,(abs_le.mp hb).1]
  · exact hne (by rw [hab])
  · have h : (b:ℝ)+1 ≤ a := by exact_mod_cast hab
    linarith only [h,ht,(abs_le.mp hb).2,(abs_le.mp ha).1]

theorem piece_retains {U : Set ℝ} {τ : ℝ} {i : Label} {r v : ℝ}
    (hr : r ≤ ((i.1-1:ℕ):ℝ)) (hv : v ≤ τ) :
    piece U τ i ⊆ retain r v := by
  intro t ht hm
  apply ht.2
  obtain ⟨q,hq,hqr,a,ha,hx⟩ := limb.mp hm
  exact limb.mpr ⟨q,hq,hqr.trans (Nat.floor_mono hr),a,ha,le_trans hx
    (div_le_div_of_nonneg_right hv (Nat.cast_nonneg q))⟩

end
end GoldbachLocal.High
