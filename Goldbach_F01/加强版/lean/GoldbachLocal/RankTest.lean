import Conjectures.Local.SpikeBridge
import Conjectures.Local.RobustCirculant
import GoldbachLocal.Scales

-- SPDX-License-Identifier: Apache-2.0
namespace GoldbachLocal
open GoldbachSpikeStudy GoldbachMatrix Finset Filter
noncomputable section

def mask (f : ℕ → ℝ) (n : ℕ) : Finset (ZMod n.sqrt) :=
  (freq f n).image fun j : ℕ => (j:ZMod n.sqrt)

theorem mask_size (f : ℕ → ℝ) (n : ℕ) :
    (mask f n).card = (freq f n).card := by
  unfold mask
  apply card_image_of_injOn
  intro i hi j hj he
  have hv := congrArg ZMod.val he
  have hi' : i < n.sqrt := mem_range.mp (mem_filter.mp hi).1
  have hj' : j < n.sqrt := mem_range.mp (mem_filter.mp hj).1
  change (i:ZMod n.sqrt).val = (j:ZMod n.sqrt).val at hv
  rwa [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hj'] at hv

/-- The threshold mask at a single large loss must retain rank at every
    dyadic precision, even after adding an unbounded divisible error. -/
theorem rank_at_spike {f : ℕ → ℝ} {n : ℕ} [NeZero n.sqrt] {P : ℝ}
    (hn : 40003 ≤ n) (hp : 0 < P) (he : energy f n ≤ (n.sqrt:ℝ)/P)
    (hx : 1/8 < f n) (b q : ℕ) (Z G : Matrix (ZMod n.sqrt) (ZMod n.sqrt) ℤ)
    (herr : 6*squareCost (circulant (mask f n)) b q Z G ≤ n.sqrt * (mask f n).card) :
    P < 2048*((rational Z).rank:ℝ) := by
  have hzero : 0 ∈ freq f n := mem_filter.mpr
    ⟨mem_range.mpr (root_pos hn), by simpa using (show (1/16:ℝ) ≤ f n by linarith)⟩
  have hk : 0 < (mask f n).card := by
    rw [mask_size]
    exact card_pos.mpr ⟨0,hzero⟩
  have hr := robust_rank (mask f n) b q Z G hk
  rw [ZMod.card] at hr
  have hh := hr herr
  rw [mask_size] at hh
  have hR : (n.sqrt:ℝ) ≤ 8*((rational Z).rank:ℝ)*((freq f n).card:ℝ) := by
    exact_mod_cast hh
  have hw : (((freq f n).card:ℝ)+3)*P < 256*(n.sqrt:ℝ) := by
    linarith only [mul_lt_mul_of_pos_right (extra_three hn hx) hp, (le_div_iff₀ hp).mp he]
  have hk' : 0 < ((freq f n).card:ℝ) := by
    rw [mask_size] at hk
    exact_mod_cast hk
  apply lt_of_mul_lt_mul_right _ hk'.le
  linarith only [hw,hR,hp]

def lowRank (f : ℕ → ℝ) (n : ℕ) (P : ℝ) : Prop :=
  ∃ h : 0 < n.sqrt,
    let : NeZero n.sqrt := ⟨h.ne'⟩
    ∃ (b q : ℕ) (Z G : Matrix (ZMod n.sqrt) (ZMod n.sqrt) ℤ),
      6*squareCost (circulant (mask f n)) b q Z G ≤ n.sqrt * (mask f n).card ∧
      2048*((rational Z).rank:ℝ) ≤ P

theorem rank_criterion {f : ℕ → ℝ} (P : ℕ → ℝ) (hs : short f)
    (hw : eventuallyEven fun n => 0 < P n ∧ energy f n ≤ (n.sqrt:ℝ)/P n) :
    targetC f ↔ eventuallyEven (fun n => 1/8 < f n → lowRank f n (P n)) := by
  rw [exact_equivalence hs]
  constructor
  · rintro ⟨N,hN,hn⟩
    exact ⟨N,hN,fun n h he hx => ((hn n h he).not_gt hx).elim⟩
  · rintro ⟨M,_,hm⟩
    obtain ⟨N,hN,hn⟩ := hw
    refine ⟨max M N, hN.trans (le_max_right _ _), ?_⟩
    intro n h he
    have hNn := (le_max_right _ _).trans h
    obtain ⟨hp,hb⟩ := hn n hNn he
    by_contra! hx
    obtain ⟨hr,b,q,Z,G,herr,hlo⟩ := hm n ((le_max_left _ _).trans h) he hx
    let : NeZero n.sqrt := ⟨hr.ne'⟩
    exact (rank_at_spike (hN.trans hNn) hp hb hx b q Z G herr).not_ge hlo

theorem thin_criterion {f : ℕ → ℝ} (P : ℕ → ℝ) (hs : short f)
    (hw : eventuallyEven fun n => 0 < P n ∧ energy f n ≤ (n.sqrt:ℝ)/P n) :
    targetC f ↔ eventuallyEven (fun n => 1/8 < f n →
      256*(n.sqrt:ℝ) ≤ (((freq f n).card:ℝ)+3)*P n) := by
  rw [exact_equivalence hs]
  constructor
  · rintro ⟨N,hN,hn⟩
    exact ⟨N,hN,fun n h he hx => ((hn n h he).not_gt hx).elim⟩
  · rintro ⟨M,_,hm⟩
    obtain ⟨N,hN,hn⟩ := hw
    refine ⟨max M N, hN.trans (le_max_right _ _), ?_⟩
    intro n h he
    have hNn := (le_max_right _ _).trans h
    obtain ⟨hp,hb⟩ := hn n hNn he
    by_contra! hx
    linarith only [mul_lt_mul_of_pos_right (extra_three (hN.trans hNn) hx) hp,
      (le_div_iff₀ hp).mp hb, hm n ((le_max_left _ _).trans h) he hx]

end
end GoldbachLocal
