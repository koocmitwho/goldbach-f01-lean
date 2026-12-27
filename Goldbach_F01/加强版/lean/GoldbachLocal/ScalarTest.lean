import GoldbachLocal.LongRuns

-- SPDX-License-Identifier: Apache-2.0
/- What cannot follow from a bound on exceptional counts alone.
   This scalar function is unrelated to the prime sum. -/
namespace GoldbachLocal.High
open Finset Real Filter GoldbachSpikeStudy
open scoped Classical
noncomputable section

def isMark (m : ℕ) : Prop := ∃ a : ℕ, m = 4^a
def isolatedModel (m : ℕ) : ℝ := if isMark m then -(m:ℝ) else 0

lemma spaced {x y : ℕ} (hx : isMark x) (hy : isMark y) (h : x < y) : 4*x ≤ y := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) ((Nat.pow_lt_pow_iff_right (by decide : 1<4)).mp h)

lemma mark_window {n W : ℕ} (hw : W ≤ n.sqrt) :
    ((range W).filter fun j => isMark (n+2*j)).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  have hW : W ≤ n := hw.trans (Nat.sqrt_le_self n)
  simp only [mem_filter,mem_range] at hi hj
  rcases lt_trichotomy i j with h | h | h
  · have := spaced hi.2 hj.2 (by omega)
    omega
  · exact h
  · have := spaced hj.2 hi.2 (by omega)
    omega

lemma isolated_count {d : ℝ} (hd : 0 < d) : CountRule isolatedModel d := by
  intro k _
  have tn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ),tn.eventually (log_room 1 (k:ℝ) d hd)]
    with n hn hh
  intro W hw hw'
  have hL : 0 < log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hle : log n ^ k ≤ (W:ℝ) := le_trans (by simpa only [Real.rpow_natCast,one_mul] using hh) hw
  have hsub : rare isolatedModel n W ⊆ (range W).filter fun j => isMark (n+2*j) := by
    intro j hj
    obtain ⟨hm,hbig⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨hm,?_⟩
    by_contra he
    have hp : 0 < ((n+2*j:ℕ):ℝ) := by exact_mod_cast (show 0 < n+2*j by omega)
    simp only [isolatedModel,ite_eq_right he,abs_zero,mul_zero] at hbig
    exact hp.not_ge hbig
  have h1 : ((rare isolatedModel n W).card:ℝ) ≤ 1 := by
    exact_mod_cast (card_le_card hsub).trans (mark_window hw')
  refine h1.trans ((le_div_iff₀ (by positivity)).mpr ?_)
  linarith only [hle,Nat.cast_nonneg (α:=ℝ) W]

lemma isolated_short : short (lossOf isolatedModel) := by
  have tn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((sqrt_window (1/3) (by norm_num)).and
    (tn.eventually (log_room 1 1 (1/3) (by norm_num))))
  refine ⟨max N 40003,le_max_right _ _,?_⟩
  intro n hn _
  obtain ⟨hw,hl⟩ := hN n ((le_max_left _ _).trans hn)
  have h40 : 40003 ≤ n := (le_max_right _ _).trans hn
  have hlog : log n ≤ (n.sqrt:ℝ) := le_trans (by simpa only [Real.rpow_one,one_mul] using hl) hw.1
  let S := (range n.sqrt).filter fun j => isMark (n+2*j)
  have he : energy (lossOf isolatedModel) n = (S.card:ℝ) := by
    have hsum : (S.card:ℝ) = ∑ _j ∈ S, (1:ℝ) := by simp
    rw [hsum]
    unfold S energy
    rw [sum_filter]
    refine sum_congr rfl fun j _ => ?_
    have hp : 0 < ((n+2*j:ℕ):ℝ) := by exact_mod_cast (show 0 < n+2*j by omega)
    by_cases h : isMark (n+2*j)
    · simp only [lossOf,isolatedModel,ite_eq_left h,neg_neg,div_self hp.ne']
      norm_num
    · simp [lossOf,isolatedModel,h]
  rw [he]
  refine le_trans (show (S.card:ℝ) ≤ 1 by exact_mod_cast (mark_window (le_refl n.sqrt))) ?_
  rwa [le_div_iff₀ (GoldbachSpikeStudy.log_pos h40),one_mul]

/-- Even simultaneous savings of every fixed logarithmic order in every
    power-length window do not force the desired pointwise statement. -/
theorem counts_do_not_force_propagation :
    ∃ D : ℕ → ℝ, short (lossOf D) ∧ (∀ d : ℝ, 0 < d → CountRule D d) ∧
      ¬ targetC (lossOf D) := by
  refine ⟨isolatedModel,isolated_short,fun _ hd => isolated_count hd,?_⟩
  rw [exact_equivalence isolated_short]
  rintro ⟨N,_,hs⟩
  have hlarge : N ≤ 4^(N+1) :=
    (Nat.le_succ _).trans (Nat.lt_pow_self (by decide : 1 < 4) (n:=N+1)).le
  have heven : Even (4^(N+1):ℕ) := Even.pow_of_ne_zero (by decide : Even 4) (by omega)
  have hm : lossOf isolatedModel (4^(N+1)) ≤ 1/8 := hs _ hlarge heven
  have hmark : isMark (4^(N+1)) := ⟨_,rfl⟩
  have hp : 0 < ((4^(N+1):ℕ):ℝ) := by positivity
  simp only [lossOf,isolatedModel,ite_eq_left hmark,neg_neg,div_self hp.ne'] at hm
  norm_num at hm

end
end GoldbachLocal.High
