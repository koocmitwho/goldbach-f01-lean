import GoldbachLocal.HighTransfer
import GoldbachLocal.RankTest

-- SPDX-License-Identifier: Apache-2.0
namespace GoldbachLocal.High
open Filter Finset Real GoldbachSpikeStudy GoldbachMatrix
open scoped Classical
noncomputable section

def CountRule (D : ℕ → ℝ) (d : ℝ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ᶠ n : ℕ in atTop,
    ∀ W : ℕ, (n:ℝ)^d ≤ W → W ≤ n.sqrt →
      ((rare D n W).card:ℝ) ≤ 34*W/(log n)^k

def localClause (f : ℕ → ℝ) (m : ℕ) : Prop :=
  energy f m < (m.sqrt:ℝ)/1024 ∧
    (1/8 < f m → m.sqrt ≤ 4*(freq f m).card)

def abundant (m : ℕ) : Prop :=
  (21/20:ℝ)*m ≤ (ordered m:ℝ) * (log (m:ℝ))^2

def holds (D : ℕ → ℝ) (m : ℕ) : Prop :=
  localClause (lossOf D) m ∧ abundant m

def failed (D : ℕ → ℝ) (n W : ℕ) :=
  (range W).filter fun j => ¬ holds D (n+2*j)

def Comparison (D : ℕ → ℝ) : Prop :=
  eventuallyEven fun n => 543/500 * (n:ℝ) ≤ pairMass primes n + 4*n*lossOf D n

theorem short_admissible (d : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ W : ℕ, (n:ℝ)^d ≤ W → W ≤ n.sqrt → admissible d n W := by
  filter_upwards [sqrt_window 0 (by norm_num)] with n h
  intro W hw hw'
  exact ⟨hw,le_trans (Nat.cast_le.mpr (Nat.mul_le_mul_left 2 hw')) h.2⟩

theorem from_count_rule {D : ℕ → ℝ} {d : ℝ} (h : CountRule D d) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ W : ℕ, (n:ℝ)^d ≤ W → W ≤ n.sqrt →
      8*((rare D n W).card:ℝ)*(log n)^k < (W:ℝ) := by
  have tn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [h (k+2) (by omega), (Real.tendsto_log_atTop.comp tn).eventually_ge_atTop 20,
    eventually_ge_atTop (1:ℕ)] with n hx hl hn
  intro W hw hW
  have h1 : 20 ≤ log (n:ℝ) := hl
  have hL : 0 < log n := by linarith only [h1]
  have hp : 0 < (W:ℝ) := (Real.rpow_pos_of_pos (by exact_mod_cast hn) d).trans_le hw
  have ha := (le_div_iff₀ (by positivity)).mp (hx W hw hW)
  rw [pow_add] at ha
  have ht : (272:ℝ) < (log n)^2 := by nlinarith only [h1]
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (Real.log (n:ℝ)))
  linarith only [ha,mul_lt_mul_of_pos_left ht hp]

theorem off_rare {D : ℕ → ℝ} {n W j : ℕ} (hn : 0 < n)
    (hj : j < W) (he : j ∉ rare D n W) :
    lossOf D (n+2*j) < 1/128 := by
  let m := n+2*j
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by unfold m; omega)
  have hv : 128*|D m| < (m:ℝ) := lt_of_not_ge fun h =>
    he (mem_filter.mpr ⟨mem_range.mpr hj,h⟩)
  exact max_lt (by norm_num)
    ((div_lt_iff₀ hp).mpr (by linarith only [hv,neg_le_abs (D m)]))

theorem inclusion {D : ℕ → ℝ} (hs : short (lossOf D)) (hc : Comparison D) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ W, failed D n W ⊆ rare D n W := by
  obtain ⟨M,hM,hm⟩ := to_budget hs
  obtain ⟨N,_,hn⟩ := hc
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop N] with n hm' hn'
  intro he W j hj
  obtain ⟨hw,hfail⟩ := mem_filter.mp hj
  by_contra hno
  have hv := off_rare (D:=D) (show 0 < n by omega) (mem_range.mp hw) hno
  have he' := he.add (even_two_mul j)
  have hb := hn _ (hn'.trans (Nat.le_add_right n (2*j))) he'
  refine hfail ⟨⟨hm _ (hm'.trans (Nat.le_add_right n (2*j))) he',fun hz => ?_⟩,?_⟩
  · linarith only [hv,hz]
  · unfold abundant
    have hp : 0 < ((n+2*j:ℕ):ℝ) := by exact_mod_cast (show 0 < n+2*j by omega)
    exact le_trans (by linarith only [hp,hb,mul_lt_mul_of_pos_left hv hp]) (to_pairs _)

theorem event_estimate {D : ℕ → ℝ} {d : ℝ} (h : CountRule D d)
    (hs : short (lossOf D)) (hc : Comparison D) (k : ℕ) (hk : 2 ≤ k) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ W : ℕ, (n:ℝ)^d ≤ W → W ≤ n.sqrt →
      ((failed D n W).card:ℝ) ≤ 34*W/(log n)^k := by
  filter_upwards [inclusion hs hc,h k hk] with n hi hh
  intro he W hw hW
  exact (Nat.cast_le.mpr (card_le_card (hi he W))).trans (hh W hw hW)

/-- A bad position forbids at most one start per offset. -/
theorem clean_run (W r : ℕ) (B : Finset ℕ) (hr : 2*r ≤ W)
    (hb : 2*B.card*r < W) :
    ∃ s : ℕ, s+r ≤ W ∧ ∀ i < r, s+i ∉ B := by
  let T := (B ×ˢ range r).image (fun p => p.1-p.2)
  have ht : T.card ≤ B.card*r := by
    have h : T.card ≤ (B ×ˢ range r).card := card_image_le
    simpa only [card_product,card_range] using h
  have hr' : ¬ (range (W/2+1)) ⊆ T := by
    intro h
    have h1 := card_le_card h
    rw [card_range] at h1
    rw [mul_assoc] at hb
    omega
  obtain ⟨s,hs,hs'⟩ := not_subset.mp hr'
  have hv := mem_range.mp hs
  refine ⟨s,by omega,?_⟩
  intro i hi hsi
  exact hs' (mem_image.mpr ⟨(s+i,i),mem_product.mpr ⟨hsi,mem_range.mpr hi⟩,Nat.add_sub_cancel _ _⟩)

theorem long_run {D : ℕ → ℝ} {d : ℝ} (hd : 0 < d) (h : CountRule D d)
    (hs : short (lossOf D)) (hc : Comparison D) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ W : ℕ, (n:ℝ)^d ≤ W → W ≤ n.sqrt →
      ∃ s : ℕ, s+⌊(log n)^k⌋₊ ≤ W ∧ ∀ i < ⌊(log n)^k⌋₊, holds D (n+2*(s+i)) := by
  have tn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [inclusion hs hc,from_count_rule h k,tn.eventually (log_room 2 (k:ℝ) d hd),
    (Real.tendsto_log_atTop.comp tn).eventually_ge_atTop 1] with n hi hh hfit hlog
  intro he W hw hW
  have hl : 1 ≤ log (n:ℝ) := hlog
  let r := ⌊log n ^ k⌋₊
  have hu : (r:ℝ) ≤ log n ^ k := Nat.floor_le (by positivity)
  have hr : 2*r ≤ W := by
    have h2 : 2*(r:ℝ) ≤ (W:ℝ) :=
      (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans
        (le_trans (by simpa only [Real.rpow_natCast] using hfit) hw)
    exact_mod_cast h2
  have hc' : 2*(rare D n W).card*r < W := by
    have h8 := hh W hw hW
    have h2 : 2*((rare D n W).card:ℝ)*(r:ℝ) < (W:ℝ) :=
      lt_of_le_of_lt (by gcongr; norm_num) h8
    exact_mod_cast h2
  obtain ⟨s,hS,hh'⟩ := clean_run W r (rare D n W) hr hc'
  refine ⟨s,hS,?_⟩
  intro i hI
  by_contra hf
  have hsi : s+i < W := lt_of_lt_of_le (Nat.add_lt_add_left hI s) hS
  exact hh' i hI (hi he W (mem_filter.mpr ⟨mem_range.mpr hsi,hf⟩))

theorem hit_subset {D : ℕ → ℝ} {n : ℕ} (hn : 0 < n) :
    freq (lossOf D) n ⊆ rare D n n.sqrt := by
  intro j hj
  by_contra he
  have h := off_rare (D:=D) hn (mem_range.mp (mem_filter.mp hj).1) he
  linarith only [h, (mem_filter.mp hj).2]

theorem mask_bound {D : ℕ → ℝ} {d : ℝ} (hd : d < 1/2)
    (h : CountRule D d) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      8*((freq (lossOf D) n).card:ℝ)*(log n)^k < (n.sqrt:ℝ) := by
  filter_upwards [from_count_rule h k,sqrt_window d hd,eventually_ge_atTop (2:ℕ)] with n hh hw hn
  have hl : 0 < log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hc : ((freq (lossOf D) n).card:ℝ) ≤ (rare D n n.sqrt).card :=
    Nat.cast_le.mpr (card_le_card (hit_subset (by omega)))
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num))
    (by positivity)) (hh n.sqrt hw.1 le_rfl)

theorem polylog_equiv {D : ℕ → ℝ} {d : ℝ} (hd : d < 1/2)
    (h : CountRule D d) (hs : short (lossOf D)) (k : ℕ) :
    targetC (lossOf D) ↔ eventuallyEven (fun n => 1/8 < lossOf D n →
      lowRank (lossOf D) n (2048*(log n)^k)) := by
  rw [exact_equivalence hs]
  constructor
  · rintro ⟨N,hN,hn⟩
    exact ⟨N,hN,fun n h' he hx => ((hn n h' he).not_gt hx).elim⟩
  · rintro ⟨M,hM,hm⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp (mask_bound hd h k)
    refine ⟨max M N,hM.trans (le_max_left _ _),?_⟩
    intro n hn he
    have hm' := (le_max_left _ _).trans hn
    have hb := hN n ((le_max_right _ _).trans hn)
    by_contra! hx
    obtain ⟨hr,b,q,Z,G,herr,hlo⟩ := hm n hm' he hx
    let : NeZero n.sqrt := ⟨hr.ne'⟩
    have ha : 0 ∈ freq (lossOf D) n := mem_filter.mpr
      ⟨mem_range.mpr hr,by simpa using (show 1/16 ≤ lossOf D n by linarith only [hx])⟩
    have hk : 0 < (mask (lossOf D) n).card := by rw [mask_size]; exact card_pos.mpr ⟨0,ha⟩
    have ht := robust_rank (mask (lossOf D) n) b q Z G hk
    rw [ZMod.card] at ht
    have hhh := ht herr
    rw [mask_size] at hhh
    have hv : (n.sqrt:ℝ) ≤ 8*((rational Z).rank:ℝ)*((freq (lossOf D) n).card:ℝ) :=
      by exact_mod_cast hhh
    have hu : ((rational Z).rank:ℝ) ≤ (log n)^k := by linarith only [hlo]
    linarith only [hv,hb,mul_le_mul_of_nonneg_right hu
      (Nat.cast_nonneg (α:=ℝ) (freq (lossOf D) n).card)]

end
end GoldbachLocal.High
