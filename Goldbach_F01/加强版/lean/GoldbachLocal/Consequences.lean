import GoldbachLocal.RankTest
import GoldbachLocal.Actual

-- SPDX-License-Identifier: Apache-2.0
namespace GoldbachLocal
open Finset Filter GoldbachSpikeStudy
open scoped Classical
noncomputable section

def loss := lossOf D

theorem one_sided (m : ℕ) :
    loss m ^ 2 ≤ (|D m| / (m:ℝ))^2 := by
  apply pow_le_pow_left₀ (le_max_left 0 _)
  exact max_le (by positivity)
    (div_le_div_of_nonneg_right (neg_le_abs (D m)) (Nat.cast_nonneg m))

theorem even_power (β : ℝ) (hβ : β < 2) :
    eventuallyEven fun n => 0 < Real.log (n:ℝ) ^ β ∧
      energy loss n ≤ (n.sqrt:ℝ)/(Real.log (n:ℝ))^β := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (sqrt_power β hβ)
  refine ⟨max 40003 N,le_max_left _ _,?_⟩
  intro n hn _
  have hL := GoldbachSpikeStudy.log_pos ((le_max_left _ _).trans hn)
  exact ⟨Real.rpow_pos_of_pos hL β, (sum_le_sum (fun j _ => one_sided (n+2*j))).trans
    (hN n ((le_max_right _ _).trans hn))⟩

theorem local_short : short loss := by
  obtain ⟨N,hN,h⟩ := even_power 1 (by norm_num)
  exact ⟨N,hN,fun n hn he => by simpa only [Real.rpow_one] using (h n hn he).2⟩

theorem strict_budget : smallBudget loss := to_budget local_short

theorem propagation_iff : cascade loss ↔ targetC loss := cascade_equiv local_short

theorem pointwise_iff : targetC loss ↔ eventuallyEven (fun n => -(1/8:ℝ)*n ≤ D n) :=
  (exact_equivalence local_short).trans (cap_iff_budget D)

theorem thin_power_iff (β : ℝ) (hβ : β < 2) :
    targetC loss ↔ eventuallyEven (fun n => 1/8 < loss n →
      256*(n.sqrt:ℝ) ≤ (((freq loss n).card:ℝ)+3)*(Real.log (n:ℝ))^β) :=
  thin_criterion (fun n => (Real.log (n:ℝ))^β) local_short (even_power β hβ)

theorem rank_power_iff (β : ℝ) (hβ : β < 2) :
    targetC loss ↔ eventuallyEven (fun n => 1/8 < loss n →
      lowRank loss n ((Real.log (n:ℝ))^β)) :=
  rank_criterion (fun n => (Real.log (n:ℝ))^β) local_short (even_power β hβ)

theorem exact_scalar_barrier :
    ∃ f : ℕ → ℝ, (∀ m, 0 ≤ f m ∧ f m ≤ 1) ∧ short f ∧ ¬ targetC f :=
  scalar_barrier

/- The following local names contain the original frozen propositions.
   No solution of C or B is assumed or declared. -/
def frozenC : Prop := by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let l (n : ℕ) := Real.log n
  let pr (x : ℕ) := if x.Prime then l x else 0
  let model (x : ℕ) : ℝ := if Nat.Coprime x 30 then 15/4 else 0
  let err (x : ℕ) := pr x - model x
  let wave (n : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℂ :=
    ∑ x ∈ Finset.Icc 3 (n-3), (f x:ℂ) * Complex.exp (2*Real.pi*Complex.I*x*t)
  let J (n : ℕ) (f g : ℕ → ℝ) (t : ℝ) :=
    (wave n f t * wave n g t * Complex.exp (-2*Real.pi*Complex.I*n*t)).re
  let r₀ (n : ℕ) : ℝ := 1/(6*(n:ℝ))
  let major (n : ℕ) (t : ℝ) := ∃ q ∈ Finset.Icc 1 (⌊l n ^ 2⌋₊), ∃ b ∈ Finset.range (q+1),
    |q*t - (b:ℝ)| ≤ l n ^ 2 / n
  let minor (n : ℕ) (t : ℝ) := @ite ℝ (major n t) (Classical.propDecidable _) 0 (J n err err t)
  let cutArc (n : ℕ) := ∫ t in r₀ n..(1/4:ℝ), minor n t
  let loss (m : ℕ) := max (0:ℝ) (-(cutArc m) / (m:ℝ))
  let win (n : ℕ) := Finset.range (Nat.sqrt n)
  exact Ev fun n => ((∑ j ∈ win n, (loss (n+2*j))^2) < (Nat.sqrt n : ℝ)/1024) ∧
    ((1/8:ℝ) < loss n → Nat.sqrt n ≤ 4 * ((win n).filter fun j => (1/16:ℝ) ≤ loss (n+2*j)).card)

def frozenB : Prop := by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let l (n : ℕ) := Real.log n
  let pr (x : ℕ) := if x.Prime then l x else 0
  let model (x : ℕ) : ℝ := if Nat.Coprime x 30 then 15/4 else 0
  let err (x : ℕ) := pr x - model x
  let wave (n : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℂ :=
    ∑ x ∈ Finset.Icc 3 (n-3), (f x:ℂ) * Complex.exp (2*Real.pi*Complex.I*x*t)
  let J (n : ℕ) (f g : ℕ → ℝ) (t : ℝ) :=
    (wave n f t * wave n g t * Complex.exp (-2*Real.pi*Complex.I*n*t)).re
  let r₀ (n : ℕ) : ℝ := 1/(6*(n:ℝ))
  let major (n : ℕ) (t : ℝ) := ∃ q ∈ Finset.Icc 1 (⌊l n ^ 2⌋₊), ∃ b ∈ Finset.range (q+1),
    |q*t - (b:ℝ)| ≤ l n ^ 2 / n
  let minor (n : ℕ) (t : ℝ) := @ite ℝ (major n t) (Classical.propDecidable _) 0 (J n err err t)
  let cutArc (n : ℕ) := ∫ t in r₀ n..(1/4:ℝ), minor n t
  exact Ev fun n => -(1/8:ℝ)*n ≤ cutArc n

theorem first_conjunct : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let l (n : ℕ) := Real.log n
  let pr (x : ℕ) := if x.Prime then l x else 0
  let model (x : ℕ) : ℝ := if Nat.Coprime x 30 then 15/4 else 0
  let err (x : ℕ) := pr x - model x
  let wave (n : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℂ :=
    ∑ x ∈ Finset.Icc 3 (n-3), (f x:ℂ) * Complex.exp (2*Real.pi*Complex.I*x*t)
  let J (n : ℕ) (f g : ℕ → ℝ) (t : ℝ) :=
    (wave n f t * wave n g t * Complex.exp (-2*Real.pi*Complex.I*n*t)).re
  let r₀ (n : ℕ) : ℝ := 1/(6*(n:ℝ))
  let major (n : ℕ) (t : ℝ) := ∃ q ∈ Finset.Icc 1 (⌊l n ^ 2⌋₊), ∃ b ∈ Finset.range (q+1),
    |q*t - (b:ℝ)| ≤ l n ^ 2 / n
  let minor (n : ℕ) (t : ℝ) := @ite ℝ (major n t) (Classical.propDecidable _) 0 (J n err err t)
  let cutArc (n : ℕ) := ∫ t in r₀ n..(1/4:ℝ), minor n t
  let loss (m : ℕ) := max (0:ℝ) (-(cutArc m) / (m:ℝ))
  let win (n : ℕ) := Finset.range (Nat.sqrt n)
  exact Ev fun n => ((∑ j ∈ win n, (loss (n+2*j))^2) < (Nat.sqrt n : ℝ)/1024)) := by
  exact strict_budget

theorem C_iff_B : frozenC ↔ frozenB := pointwise_iff

theorem C_iff_rank (β : ℝ) (hβ : β < 2) :
    frozenC ↔ eventuallyEven (fun n => 1/8 < loss n → lowRank loss n ((Real.log (n:ℝ))^β)) :=
  rank_power_iff β hβ

end
end GoldbachLocal
