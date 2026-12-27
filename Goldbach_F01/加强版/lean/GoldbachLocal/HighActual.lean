import GoldbachLocal.HighTransfer
import GoldbachLocal.Weighted
import GoldbachLocal.FocusQuantitative
import Conjectures.Goldbach.DivisorCountSubpower

-- SPDX-License-Identifier: Apache-2.0
namespace GoldbachLocal.High
open Finset Filter Real GoldbachSpikeStudy
open scoped Classical
noncomputable section

/-- The logarithmic exponent is arbitrary and fixed before the starting
    point is chosen. No effective starting point is asserted here. -/
theorem exception_count (δ : ℝ) (hδ : 0 < δ) (hδ' : (1:ℝ)/3+δ ≤ 1)
    (k : ℕ) (hk : 2 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ W, admissible ((1:ℝ)/3+δ) n W → W ≤ n.sqrt →
      ((rare D n W).card:ℝ) ≤ 34*W/(log (n:ℝ))^k :=
  exceptional_from_data (by linarith only [hδ]) hδ' D actual_cut
    (fun X _ hp hh => KcOmegaVeryShortAsymptotic.ShortParseval.norm_sum_Ioc_ee_le 0 X hp hh)
    (fun q hq => Conjectures.Goldbach.DeepThreeQuartersFromFareyError_aux.totient_ratio_le q hq)
    (fun X Q => KcOmegaVeryShortAsymptotic.MinorArcs.measurableSet_minorArcs X Q Q)
    (fun B hB => PerelliPintzMajor.grh_approx B (2*B) hB)
    Conjectures.Goldbach.DivisorCountSubpower k hk
    (PerelliPintzFinal.local_input LFunction_eq_zero_re ((k+4:ℕ):ℝ) δ (by positivity) hδ)

theorem all_counts {d : ℝ} (hd : 1/3 < d) (hd' : d ≤ 1) : CountRule D d := by
  intro k hk
  have hδ : 0 < d - 1/3 := sub_pos.mpr hd
  have he : (1:ℝ)/3+(d-1/3) = d := by ring
  have ha := exception_count (d-1/3) hδ (by rw [he]; exact hd') k hk
  rw [he] at ha
  filter_upwards [ha,short_admissible d] with n h1 h2
  exact fun W hw hW => h1 W (h2 W hw hW) hW

theorem actual_comparison : Comparison D := GoldbachLocal.transfer

theorem all_fixed_windows {d : ℝ} (hd : 1/3 < d) (hd' : d < 1/2) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ W : ℕ, (n:ℝ)^d ≤ W → W ≤ n.sqrt →
      8*((badStarts n W).card:ℝ)*(log n)^k < (W:ℝ) :=
  uniform_fixed (all_counts hd (by linarith only [hd'])) local_short actual_comparison k

theorem all_positive_runs {d : ℝ} (hd : 1/3 < d) (hd' : d < 1/2) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ W : ℕ, (n:ℝ)^d ≤ W → W ≤ n.sqrt →
      ∃ j : ℕ, 1 ≤ j ∧ j+⌊log n^k⌋₊ ≤ W ∧
        ∀ i < ⌊log n^k⌋₊, plentiful n (j+i) ∧ holds D (n+2*(j+i)) :=
  positive_run (by linarith only [hd]) (all_counts hd (by linarith only [hd']))
    local_short actual_comparison k

theorem all_rank_tests (k : ℕ) :
    frozenC ↔ eventuallyEven (fun n => 1/8 < loss n →
      lowRank loss n (2048*(log n)^k)) :=
  polylog_equiv (by norm_num : (5:ℝ)/12 < 1/2)
    (all_counts (by norm_num) (by norm_num)) local_short k

/-- The order of the quantifiers is important: first fix k, then choose N. -/
theorem stronger_F01 (k : ℕ) :
    eventuallyEven fun n => 8*((badStarts n n.sqrt).card:ℝ)*(log n)^k < (n.sqrt:ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((all_fixed_windows (d:=(5:ℝ)/12) (by norm_num) (by norm_num) k).and
      (sqrt_window ((5:ℝ)/12) (by norm_num)))
  refine ⟨max N 40003,le_max_right _ _,?_⟩
  intro n hn he
  obtain ⟨ha,hb⟩ := hN n ((le_max_left _ _).trans hn)
  exact ha he _ hb.1 le_rfl

def originalLeftPoor (n : ℕ) := (Ico 1 n.sqrt).filter fun j =>
  ¬ ((n:ℝ) ≤ 1000*((fixedLeft n j).card:ℝ)*(log n)^2)

theorem comparison_original : eventuallyEven fun n =>
    ((originalLeftPoor n).card:ℝ)*log n ≤ 16*(n.sqrt:ℝ) := by
  obtain ⟨N,hN,h⟩ := stronger_F01 1
  refine ⟨N,hN,?_⟩
  intro n hn he
  have hl : 0 < log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hsub : originalLeftPoor n ⊆ badStarts n n.sqrt := by
    intro j hj
    obtain ⟨hx,hno⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨hx,fun hyes => hno ?_⟩
    exact (show (n:ℝ) ≤ 2*((fixedLeft n j).card:ℝ)*(log n)^2 from hyes).trans
      (by gcongr; norm_num)
  have hc := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hsub)) hl.le
  have ht : 8*((badStarts n n.sqrt).card:ℝ)*log n < (n.sqrt:ℝ) := by
    simpa only [pow_one] using h n hn he
  linarith only [hc,ht,Nat.cast_nonneg (α:=ℝ) n.sqrt]

theorem same_F01_by_tensor : (by
  classical
  let Ev (P : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → P n
  let H (n : ℕ) := Nat.sqrt n
  let l (n : ℕ) := Real.log n
  let S (n : ℕ) := (Finset.Icc 3 (n-3)).filter fun x => x.Prime ∧ (n-x).Prime
  let W (n : ℕ) := Finset.Ico 1 (H n)
  let A (n j : ℕ) := (Finset.Icc 3 (n/2)).filter fun x => x.Prime ∧ (n+2*j-x).Prime
  let rich (n j : ℕ) := (n:ℝ) ≤ 1000 * ((A n j).card:ℝ) * l n ^ 2
  exact Ev fun n => (((W n).filter fun j => ¬ rich n j).card:ℝ) * l n ≤ 16 * (H n:ℝ)) := by
  exact comparison_original

end
end GoldbachLocal.High
