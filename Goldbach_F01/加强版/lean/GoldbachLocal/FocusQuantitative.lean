import GoldbachLocal.LongRuns

-- SPDX-License-Identifier: Apache-2.0
/- Stronger thresholds on exactly the fixed left endpoint used by F01.
   This file does not import the proof of F01. -/
namespace GoldbachLocal.High
open Filter Real Finset GoldbachSpikeStudy
open scoped Classical
noncomputable section

def fixedLeft (n j : ℕ) :=
  (Icc 3 (n/2)).filter fun x => x.Prime ∧ (n+2*j-x).Prime

def plentiful (n j : ℕ) : Prop :=
  (n:ℝ) ≤ 2*((fixedLeft n j).card:ℝ)*(log n)^2

def badStarts (n W : ℕ) :=
  (Ico 1 W).filter fun j => ¬ plentiful n j

theorem fold_ordered (n j : ℕ) :
    ordered (n+2*j) ≤ 2*((fixedLeft n j).card+j) := by
  let m := n+2*j
  let all := (Icc 3 (m-3)).filter fun x => x.Prime ∧ (m-x).Prime
  let T := fixedLeft n j ∪ Ioc (n/2) (m/2)
  have ht : T.card ≤ (fixedLeft n j).card + j := by
    refine (card_union_le _ _).trans ?_
    rw [Nat.card_Ioc]
    unfold m
    omega
  have half (x : ℕ) (hx : x ∈ all) (hu : x ≤ m/2) : x ∈ T := by
    obtain ⟨hr,hp,hq⟩ := mem_filter.mp hx
    by_cases h : x ≤ n/2
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hr).1,h⟩,hp,hq⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨not_le.mp h,hu⟩)
  have sub : all ⊆ T ∪ T.image (fun x => m-x) := by
    intro x hx
    by_cases h : x ≤ m/2
    · exact mem_union_left _ (half x hx h)
    · obtain ⟨hr,hp,hq⟩ := mem_filter.mp hx
      obtain ⟨hl,hu⟩ := mem_Icc.mp hr
      have he : m-(m-x) = x := by omega
      have hy : m-x ∈ all := mem_filter.mpr
        ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hq,by rw [he]; exact hp⟩
      exact mem_union_right _ (mem_image.mpr ⟨m-x,half _ hy (by omega),he⟩)
  exact ((card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add ht
    (card_image_le.trans ht)))).trans_eq (two_mul _).symm

theorem half_room :
    ∀ᶠ n : ℕ in atTop, ∀ j < n.sqrt, abundant (n+2*j) → plentiful n j := by
  have tn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (4:ℕ), (Real.tendsto_log_atTop.comp tn).eventually_ge_atTop 100,
    tn.eventually (log_room 1000 (2:ℕ) (1/2) (by norm_num))] with n hn hl hh
  intro j hj ha
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h100 : 100 ≤ log n := hl
  have hL : 0 < log n := by linarith only [h100]
  have hslack : 1000*(n.sqrt:ℝ)*(log n)^2 ≤ (n:ℝ) := by
    have h₂ : 1000*(log n)^2 ≤ Real.sqrt n := by
      rw [Real.sqrt_eq_rpow]
      simpa only [Real.rpow_natCast] using hh
    have hs : (n.sqrt:ℝ) ≤ Real.sqrt n :=
      (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast Nat.sqrt_le' n)
    calc
      _ = (n.sqrt:ℝ)*(1000*(log n)^2) := by ring
      _ ≤ Real.sqrt n * Real.sqrt n := mul_le_mul hs h₂ (by positivity) (by positivity)
      _ = (n:ℝ) := Real.mul_self_sqrt hn0.le
  let m := n+2*j
  have hnm : n ≤ m := Nat.le_add_right _ _
  have hn' : (n:ℝ) ≤ (m:ℝ) := Nat.cast_le.mpr hnm
  have hm2 : m ≤ 2*n := by
    have hj' := (Nat.le_sqrt'.mp hj.le)
    unfold m
    nlinarith
  have hlm : 0 ≤ log m := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  have hlog : log m ≤ (101/100) * log n := by
    have he := Real.log_le_log (hn0.trans_le hn') (show (m:ℝ) ≤ 2*n by exact_mod_cast hm2)
    rw [Real.log_mul (by norm_num) hn0.ne'] at he
    linarith only [he,h100,Real.log_two_lt_d9]
  have hb : (ordered m:ℝ) ≤ 2*(((fixedLeft n j).card:ℝ)+(n.sqrt:ℝ)) := by
    exact_mod_cast (fold_ordered n j).trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_left hj.le _))
  have hc : (21/20:ℝ)*m ≤ 2*(((fixedLeft n j).card:ℝ)+(n.sqrt:ℝ))*((101/100)*log n)^2 :=
    ha.trans (mul_le_mul hb (pow_le_pow_left₀ hlm hlog 2) (sq_nonneg _) (by positivity))
  unfold plentiful
  linarith only [hc,hslack,hn',hn0]

theorem fixed_inclusion {D : ℕ → ℝ} (hs : short (lossOf D)) (hc : Comparison D) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ W ≤ n.sqrt, badStarts n W ⊆ rare D n W := by
  filter_upwards [half_room, inclusion hs hc] with n hg hi
  intro he W hw j hj
  obtain ⟨hij,hbad⟩ := mem_filter.mp hj
  have ht := (mem_Ico.mp hij).2
  exact hi he W (mem_filter.mpr ⟨mem_range.mpr ht,
    fun hh => hbad (hg j (ht.trans_le hw) hh.2)⟩)

theorem uniform_fixed {D : ℕ → ℝ} {d : ℝ} (h : CountRule D d)
    (hs : short (lossOf D)) (hc : Comparison D) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ W : ℕ, (n:ℝ)^d ≤ W → W ≤ n.sqrt →
      8*((badStarts n W).card:ℝ)*(log n)^k < (W:ℝ) := by
  filter_upwards [fixed_inclusion hs hc,from_count_rule h k,eventually_ge_atTop (2:ℕ)] with n hi hb hn
  intro he W hw hW
  have hl : 0 < log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  apply lt_of_le_of_lt _ (hb W hw hW)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card (hi he W hW))) (by norm_num)) (by positivity)

/-- Require at least one positive shift, including when the clean block
    produced by the combinatorial argument starts at zero. -/
theorem positive_run {D : ℕ → ℝ} {d : ℝ} (hd : 0 < d) (h : CountRule D d)
    (hs : short (lossOf D)) (hc : Comparison D) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ W : ℕ, (n:ℝ)^d ≤ W → W ≤ n.sqrt →
      ∃ j : ℕ, 1 ≤ j ∧ j+⌊log n^k⌋₊ ≤ W ∧
        ∀ i < ⌊log n^k⌋₊, plentiful n (j+i) ∧ holds D (n+2*(j+i)) := by
  have tn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [half_room,inclusion hs hc,from_count_rule h k,
    tn.eventually (log_room 4 (k:ℝ) d hd), (Real.tendsto_log_atTop.comp tn).eventually_ge_atTop 1]
    with n hh hi hb hfit ht
  intro he W hw hW
  let r := ⌊log n^k⌋₊
  have hL : 1 ≤ log n := ht
  have hl : 1 ≤ log n^k := one_le_pow₀ hL
  have hr : ((r+1:ℕ):ℝ) ≤ 2*log n^k := by
    rw [Nat.cast_add,Nat.cast_one]
    have hx : (r:ℝ) ≤ log n^k := Nat.floor_le (by positivity)
    linarith only [hl,hx]
  have hs' : 2*(r+1) ≤ W := by
    have hh' : 4*log n^k ≤ (W:ℝ) := le_trans (by simpa only [Real.rpow_natCast] using hfit) hw
    exact_mod_cast (show 2*((r+1:ℕ):ℝ) ≤ W by linarith only [hr,hh'])
  have small : 2*(rare D n W).card*(r+1) < W := by
    have ht' := hb W hw hW
    have hn : 0 ≤ ((rare D n W).card:ℝ) := Nat.cast_nonneg _
    have ht'' : 2*((rare D n W).card:ℝ)*((r+1:ℕ):ℝ) < W := by
      linarith only [ht',mul_le_mul_of_nonneg_left hr hn, Nat.cast_nonneg (α:=ℝ) W]
    exact_mod_cast ht''
  obtain ⟨s,hs0,hs1⟩ := clean_run W (r+1) (rare D n W) hs' small
  refine ⟨s+1,by omega,by omega,?_⟩
  intro i hi'
  have hsi : s+1+i < W := by change i < r at hi'; omega
  have hx : holds D (n+2*(s+1+i)) := by
    by_contra hx
    have bad := hi he W (mem_filter.mpr ⟨mem_range.mpr hsi,hx⟩)
    rw [show s+1+i=s+(i+1) by omega] at bad
    exact hs1 _ (Nat.succ_lt_succ hi') bad
  exact ⟨hh _ (hsi.trans_le hW) hx.2,hx⟩

end
end GoldbachLocal.High
