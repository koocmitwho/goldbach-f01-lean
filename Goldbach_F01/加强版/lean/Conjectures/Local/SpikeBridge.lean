import Mathlib

-- SPDX-License-Identifier: Apache-2.0
/- Independent finite and asymptotic reductions for the local spike problem.
   The two-error matrix test is a finite row-cover argument inspired by the
   rank discussion in OpenAI, Arithmetic tensor geometry, December 2026.
   No tensor or prime-distribution estimate is taken as an axiom. -/
namespace GoldbachSpikeStudy

open Finset

/-- The row index is a shift by two on the even targets, including zero. -/
noncomputable def freq (f : ℕ → ℝ) (n : ℕ) : Finset ℕ :=
  (range (Nat.sqrt n)).filter fun j => (1 / 16 : ℝ) ≤ f (n + 2*j)

noncomputable def energy (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range (Nat.sqrt n), (f (n + 2*j))^2

def eventuallyEven (P : ℕ → Prop) : Prop :=
  ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → P n

def short (f : ℕ → ℝ) : Prop :=
  eventuallyEven fun n => energy f n ≤ (Nat.sqrt n : ℝ) / Real.log n

def smallBudget (f : ℕ → ℝ) : Prop :=
  eventuallyEven fun n => energy f n < (Nat.sqrt n : ℝ) / 1024

def cascade (f : ℕ → ℝ) : Prop :=
  eventuallyEven fun n => (1 / 8 : ℝ) < f n → Nat.sqrt n ≤ 4 * (freq f n).card

def cap (f : ℕ → ℝ) : Prop :=
  eventuallyEven fun n => f n ≤ (1 / 8 : ℝ)

def targetC (f : ℕ → ℝ) : Prop :=
  eventuallyEven fun n => energy f n < (Nat.sqrt n : ℝ) / 1024 ∧
    ((1 / 8 : ℝ) < f n → Nat.sqrt n ≤ 4 * (freq f n).card)

theorem root_pos {n : ℕ} (hn : 40003 ≤ n) : 0 < Nat.sqrt n := by
  have h := Nat.sqrt_le_sqrt (show 1 ≤ n by omega)
  change 1 ≤ Nat.sqrt n
  simpa using h

theorem log_pos {n : ℕ} (hn : 40003 ≤ n) : 0 < Real.log (n : ℝ) := by
  exact Real.log_pos (by exact_mod_cast (show 1 < n by omega))

theorem to_budget {f : ℕ → ℝ} (h : short f) : smallBudget f := by
  obtain ⟨N, hN, hs⟩ := h
  obtain ⟨K, hK⟩ := exists_nat_gt (Real.exp 1024)
  refine ⟨max N K, hN.trans (le_max_left _ _), ?_⟩
  intro n hn he
  have hNn := (le_max_left _ _).trans hn
  have hKn : (K : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have logbig : 1024 < Real.log (n : ℝ) :=
    (Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos (1024 : ℝ)])).mpr (hK.trans_le hKn)
  exact (hs n hNn he).trans_lt
    (div_lt_div_of_pos_left (by exact_mod_cast root_pos (hN.trans hNn)) (by norm_num) logbig)

/-- A point above 1/8 costs more than four ordinary hits at level 1/16. -/
theorem extra_three {f : ℕ → ℝ} {n : ℕ} (hn : 40003 ≤ n)
    (hspike : (1 / 8 : ℝ) < f n) :
    ((freq f n).card : ℝ) + 3 < 256 * energy f n := by
  have h0 : 0 ∈ freq f n := by
    apply mem_filter.mpr
    exact ⟨mem_range.mpr (root_pos hn), by simpa using (show (1/16:ℝ) ≤ f n by linarith)⟩
  let v : ℕ → ℝ := fun j => (f (n+2*j))^2
  have h0' : 4 < 256 * v 0 := by
    have h := pow_lt_pow_left₀ hspike (by norm_num) (by decide : 2 ≠ 0)
    simp only [v, mul_zero, add_zero]
    linarith only [h]
  have rest : ((((freq f n).erase 0).card : ℕ) : ℝ) ≤ 256 * ∑ j ∈ (freq f n).erase 0, v j := by
    rw [mul_sum]
    calc
      _ = ∑ _j ∈ (freq f n).erase 0, (1 : ℝ) := by simp
      _ ≤ _ := by
        refine sum_le_sum fun j hj => ?_
        have h : (1/16 : ℝ) ≤ f (n+2*j) := (mem_filter.mp (mem_of_mem_erase hj)).2
        have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/16) h 2
        unfold v
        linarith only [hs]
  have hcard : ((((freq f n).erase 0).card : ℕ) : ℝ) + 1 = (freq f n).card :=
    by exact_mod_cast card_erase_add_one h0
  have hsum : (∑ j ∈ freq f n, v j) ≤ energy f n :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  rw [← add_sum_erase _ _ h0] at hsum
  linarith only [h0', rest, hcard, hsum]

theorem count_at_spike {f : ℕ → ℝ} {n : ℕ} (hn : 40003 ≤ n)
    (hs : energy f n ≤ (Nat.sqrt n : ℝ) / Real.log n)
    (hx : (1/8:ℝ) < f n) :
    (((freq f n).card : ℝ) + 3) * Real.log n < 256 * (Nat.sqrt n : ℝ) := by
  have h := extra_three hn hx
  have hl := log_pos hn
  have h' := (le_div_iff₀ hl).mp hs
  linarith only [mul_lt_mul_of_pos_right h hl, h']

theorem exact_equivalence {f : ℕ → ℝ} (hs : short f) :
    targetC f ↔ cap f := by
  constructor
  · rintro ⟨N, hN, hx⟩
    refine ⟨N,hN,?_⟩
    intro n hn he
    obtain ⟨hbudget,hprop⟩ := hx n hn he
    by_contra! h
    have hcount : (Nat.sqrt n : ℝ) ≤ 4 * ((freq f n).card : ℝ) := by exact_mod_cast hprop h
    linarith only [extra_three (hN.trans hn) h, hbudget, hcount]
  · rintro ⟨N,hN,hcap⟩
    obtain ⟨K,_,hsmall⟩ := to_budget hs
    refine ⟨max N K, hN.trans (le_max_left _ _), ?_⟩
    intro n hn he
    exact ⟨hsmall n ((le_max_right _ _).trans hn) he,
      fun h => ((hcap n ((le_max_left _ _).trans hn) he).not_gt h).elim⟩

/-- The required density may decay like 1/log n. The +3 correction is exact. -/
theorem thin_test {f : ℕ → ℝ} (hs : short f) :
    targetC f ↔ eventuallyEven (fun n => (1/8 : ℝ) < f n →
      256 * (Nat.sqrt n : ℝ) ≤ (((freq f n).card : ℝ) + 3) * Real.log n) := by
  rw [exact_equivalence hs]
  constructor
  · rintro ⟨N,hN,h⟩
    exact ⟨N,hN,fun n hn he hv => ((h n hn he).not_gt hv).elim⟩
  · rintro ⟨N,hN,h⟩
    obtain ⟨K,_,hk⟩ := hs
    refine ⟨max N K,hN.trans (le_max_left _ _),?_⟩
    intro n hn he
    have hNn := (le_max_left _ _).trans hn
    by_contra! hv
    exact (count_at_spike (hN.trans hNn) (hk n ((le_max_right _ _).trans hn) he) hv).not_ge
      (h n hNn he hv)

/- A finite, two-place obstruction. M is an integral numerator at dyadic
   precision b. The matrix G is unrestricted except for its factor of
   2^(b+q+1). The squared error is measured after clearing denominators. -/
def rowSet (H : ℕ) (A : Finset ℕ) (i : ℕ) : Finset ℕ :=
  A.image fun a => (i+a) % H

def wireError (H : ℕ) (A : Finset ℕ) (b q : ℕ) (M G : ℕ → ℕ → ℤ)
    (i j : ℕ) : ℤ :=
  (if j ∈ rowSet H A i then (2 : ℤ)^b else 0) - M i j - 2^(b+q+1) * G i j

def cost (H : ℕ) (A : Finset ℕ) (b q : ℕ) (M G : ℕ → ℕ → ℤ) : ℕ :=
  ∑ j ∈ range H, ∑ i ∈ range H, (wireError H A b q M G i j).natAbs ^ 2

def generated (H b q : ℕ) (M : ℕ → ℕ → ℤ) (B : Finset ℕ) : Prop :=
  ∀ i ∈ range H, ∃ c : ℕ → ℤ, ∀ j ∈ range H,
    (2 : ℤ)^(b+q+1) ∣ M i j - ∑ k ∈ B, c k * M k j

/-- Any column missed by all generating rows incurs at least one unit of
    squared error. The error can be on the diagonal or on a generating row. -/
theorem pay_column {H : ℕ} {A : Finset ℕ} {b q : ℕ} {M G : ℕ → ℕ → ℤ}
    {B : Finset ℕ} (hA : 0 ∈ A) (hB : B ⊆ range H) (hgen : generated H b q M B)
    {j : ℕ} (hj : j ∈ range H) (hmiss : j ∉ B.biUnion (rowSet H A)) :
    1 ≤ ∑ i ∈ range H, (wireError H A b q M G i j).natAbs ^ 2 := by
  by_contra! h
  have hfit (i : ℕ) (hi : i ∈ range H) : wireError H A b q M G i j = 0 := by
    have hs := single_le_sum (s := range H)
      (f := fun i => (wireError H A b q M G i j).natAbs ^ 2) (fun _ _ => Nat.zero_le _) hi
    have hz : (wireError H A b q M G i j).natAbs ^ 2 = 0 := by omega
    exact Int.natAbs_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hz)
  let D : ℤ := 2 ^ (b + q + 1)
  have hrow (i) (hi : i ∈ B) : D ∣ M i j := by
    have hout : j ∉ rowSet H A i := fun h' => hmiss (mem_biUnion.mpr ⟨i, hi, h'⟩)
    have hx := hfit i (hB hi)
    unfold wireError at hx
    rw [ite_eq_right hout] at hx
    refine ⟨-G i j, ?_⟩
    unfold D
    linarith only [hx]
  obtain ⟨c,hc⟩ := hgen j hj
  have hgenj : D ∣ ∑ i ∈ B, c i * M i j :=
    dvd_sum fun i hi => dvd_mul_of_dvd_right (hrow i hi) _
  have hmain : D ∣ M j j := by
    simpa only [sub_add_cancel] using dvd_add (hc j hj) hgenj
  have hdiag : j ∈ rowSet H A j := mem_image.mpr
    ⟨0, hA, by rw [add_zero, Nat.mod_eq_of_lt (mem_range.mp hj)]⟩
  have h0 := hfit j hj
  unfold wireError at h0
  rw [ite_eq_left hdiag] at h0
  have ht : (2 : ℤ)^b = M j j + D * G j j := by unfold D; linarith only [h0]
  have hd : (2 : ℤ)^(b+q+1) ∣ (2 : ℤ)^b := by rw [ht]; exact dvd_add hmain (dvd_mul_right _ _)
  have hd' : (2 : ℕ)^(b+q+1) ∣ (2 : ℕ)^b := by exact_mod_cast hd
  have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2:ℕ))).mp hd'
  omega

theorem row_price {H : ℕ} {A : Finset ℕ} {b q : ℕ} {M : ℕ → ℕ → ℤ}
    {B : Finset ℕ} (hA : 0 ∈ A) (hB : B ⊆ range H) (hgen : generated H b q M B)
    (G : ℕ → ℕ → ℤ) : H ≤ B.card * A.card + cost H A b q M G := by
  let S := B.biUnion (rowSet H A)
  have hsub : S.card ≤ B.card * A.card := by
    calc
      S.card ≤ ∑ i ∈ B, (rowSet H A i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ B, A.card := sum_le_sum fun _ _ => card_image_le
      _ = _ := by simp
  have hrest : ((range H) \ S).card ≤ cost H A b q M G := by
    calc
      _ = ∑ _j ∈ (range H) \ S, (1:ℕ) := by simp
      _ ≤ ∑ j ∈ (range H) \ S, ∑ i ∈ range H, (wireError H A b q M G i j).natAbs ^ 2 := by
        refine sum_le_sum fun j hj => ?_
        exact pay_column hA hB hgen (mem_sdiff.mp hj).1 (mem_sdiff.mp hj).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)
  have hcover : range H ⊆ S ∪ (range H \ S) := by
    intro j hj
    by_cases h : j ∈ S
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hj,h⟩)
  have hcard := (card_le_card hcover).trans (card_union_le S _)
  rw [card_range] at hcard
  exact hcard.trans (Nat.add_le_add hsub hrest)

def compressible (f : ℕ → ℝ) (n : ℕ) : Prop :=
  ∃ (b q : ℕ) (M G : ℕ → ℕ → ℤ) (B : Finset ℕ),
    B ⊆ range (Nat.sqrt n) ∧ generated (Nat.sqrt n) b q M B ∧
    512 * (B.card : ℝ) ≤ Real.log n ∧
    2 * cost (Nat.sqrt n) (freq f n) b q M G ≤ Nat.sqrt n

/-- A large initial loss is incompatible with a low-cost representation,
    even with an unrestricted multiple of the modulus added to each cell. -/
theorem no_cheap_spike {f : ℕ → ℝ} {n : ℕ} (hn : 40003 ≤ n)
    (hs : energy f n ≤ (Nat.sqrt n : ℝ) / Real.log n)
    (hx : (1/8:ℝ) < f n) : ¬ compressible f n := by
  rintro ⟨b,q,M,G,B,hB,hgen,hsize,hcost⟩
  have hA : 0 ∈ freq f n := mem_filter.mpr
    ⟨mem_range.mpr (root_pos hn), by simpa using (show (1/16:ℝ) ≤ f n by linarith)⟩
  have h := row_price hA hB hgen G
  have hb : (Nat.sqrt n : ℝ) ≤ 2 * (B.card : ℝ) * ((freq f n).card : ℝ) := by
    exact_mod_cast (show Nat.sqrt n ≤ 2 * B.card * (freq f n).card by
      rw [mul_assoc]
      omega)
  have hc := count_at_spike hn hs hx
  have lo := log_pos hn
  linarith only [hc, mul_le_mul_of_nonneg_right hsize (Nat.cast_nonneg (α := ℝ) (freq f n).card),
    hb, lo]

/-- The short-window hypothesis alone still allows arbitrarily late single
    spikes. This concerns a scalar model, not the arithmetic integral. -/
theorem scalar_barrier :
    ∃ f : ℕ → ℝ, (∀ m, 0 ≤ f m ∧ f m ≤ 1) ∧ short f ∧ ¬ targetC f := by
  classical
  let P := fun k : ℕ => ∃ a : ℕ, k = 4^a
  let f := fun k => if P k then (1 : ℝ) else 0
  have apart {x y : ℕ} (hx : P x) (hy : P y) (hxy : x < y) : 4*x ≤ y := by
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) ((Nat.pow_lt_pow_iff_right (by decide : 1<4)).mp hxy)
  have hb (n : ℕ) : energy f n ≤ 1 := by
    let H := n.sqrt
    let S := (range H).filter fun j => P (n+2*j)
    have hH : H ≤ n := Nat.sqrt_le_self n
    have uniq : S.card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      simp only [S, mem_filter, mem_range] at hi hj
      rcases lt_trichotomy i j with hij | hij | hij
      · have := apart hi.2 hj.2 (by omega)
        omega
      · exact hij
      · have := apart hj.2 hi.2 (by omega)
        omega
    have he : energy f n = (S.card : ℝ) := by
      unfold energy f
      simp only [ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0), ← sum_filter]
      rw [sum_const, nsmul_eq_mul, mul_one]
    rw [he]
    exact_mod_cast uniq
  have hs : short f := by
    refine ⟨40003, le_rfl, ?_⟩
    intro n hn _
    apply (hb n).trans
    rw [le_div_iff₀ (log_pos hn), one_mul]
    have hbig : (10 : ℝ) ≤ (n.sqrt : ℝ) := by
      have : 10 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
      exact_mod_cast this
    have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hx : (n:ℝ) ≤ ((n.sqrt:ℝ)+1)^2 := by
      exact_mod_cast (Nat.lt_succ_sqrt' n).le
    have hlog := Real.log_le_log hpos hx
    rw [Real.log_pow] at hlog
    have h₁ := Real.log_le_sub_one_of_pos
      (show (0:ℝ) < ((n.sqrt:ℝ)+1)/4 by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at h₁
    have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
    norm_num at hlog h₂
    linarith
  refine ⟨f, fun m => by unfold f; split <;> norm_num, hs, ?_⟩
  rw [exact_equivalence hs]
  rintro ⟨N, _, hc⟩
  have hlarge : N ≤ 4^(N+1) :=
    (Nat.le_succ _).trans (Nat.lt_pow_self (by decide : 1 < 4) (n := N+1)).le
  have ev : Even (4^(N+1) : ℕ) := Even.pow_of_ne_zero (by decide : Even 4) (by omega)
  have hx := hc _ hlarge ev
  have he : P (4^(N+1)) := ⟨_,rfl⟩
  norm_num [f, he] at hx

/-- The first half is strict and propagation is equivalent to the full
    estimate once the short mean square is known. -/
theorem cascade_equiv {f : ℕ → ℝ} (hs : short f) : cascade f ↔ targetC f := by
  constructor
  · rintro ⟨N,hN,h⟩
    obtain ⟨K,_,hm⟩ := to_budget hs
    refine ⟨max N K,hN.trans (le_max_left _ _),?_⟩
    intro n hn he
    exact ⟨hm n ((le_max_right _ _).trans hn) he, h n ((le_max_left _ _).trans hn) he⟩
  · rintro ⟨N,hN,h⟩
    exact ⟨N,hN,fun n hn he => (h n hn he).2⟩

theorem cap_of_price {f : ℕ → ℝ} (hs : short f)
    (hc : eventuallyEven fun n => (1/8:ℝ) < f n → compressible f n) : targetC f := by
  rw [exact_equivalence hs]
  obtain ⟨N,hN,h⟩ := hs
  obtain ⟨K,_,hh⟩ := hc
  refine ⟨max N K,hN.trans (le_max_left _ _),?_⟩
  intro n hn he
  have hNn := (le_max_left _ _).trans hn
  by_contra! hv
  exact no_cheap_spike (hN.trans hNn) (h n hNn he) hv
    (hh n ((le_max_right _ _).trans hn) he hv)

noncomputable def lossOf (D : ℕ → ℝ) (n : ℕ) : ℝ := max 0 (-D n / (n:ℝ))

theorem cap_iff_budget (D : ℕ → ℝ) :
    cap (lossOf D) ↔ eventuallyEven (fun n => -(1/8 : ℝ)*n ≤ D n) := by
  constructor
  · rintro ⟨N,hN,h⟩
    refine ⟨N,hN,?_⟩
    intro n hn he
    have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have ht : -D n / (n:ℝ) ≤ 1/8 := (le_max_right _ _).trans (h n hn he)
    linarith only [(div_le_iff₀ hpos).mp ht]
  · rintro ⟨N,hN,h⟩
    refine ⟨N,hN,?_⟩
    intro n hn he
    have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    refine max_le (by norm_num) ((div_le_iff₀ hpos).mpr ?_)
    linarith only [h n hn he]

theorem event_bound {f : ℕ → ℝ} {n : ℕ} (hn : 40003 ≤ n)
    (hs : energy f n ≤ (Nat.sqrt n : ℝ) / Real.log n)
    {S : Finset ℕ} (hS : S ⊆ range (Nat.sqrt n)) {C : ℝ} (hC : 0 ≤ C)
    (hp : ∀ j ∈ S, 1 ≤ C * f (n + 2*j) ^ 2) :
    (S.card : ℝ) * Real.log n ≤ C * (Nat.sqrt n : ℝ) := by
  have hsum : (S.card : ℝ) ≤ C * energy f n := by
    calc
      _ = ∑ _ ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ j ∈ S, C * f (n + 2*j) ^ 2 := sum_le_sum hp
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _)) hC
  have hl := log_pos hn
  exact (mul_le_mul_of_nonneg_right hsum hl.le).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hl).mp hs) hC)

def good (m : ℕ) : Prop := ∃ p ∈ Icc 3 (m-3), Nat.Prime p ∧ Nat.Prime (m-p)

noncomputable def pairMass (pr : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ x ∈ Icc 3 (m-3), pr x * pr (m-x)

noncomputable def primes (m : ℕ) : ℝ := if m.Prime then Real.log m else 0

theorem mass_zero {m : ℕ} (hno : ¬ good m) : pairMass primes m = 0 := by
  apply sum_eq_zero
  intro p hp
  by_cases h : p.Prime
  · have hq : ¬ (m-p).Prime := fun hq => hno ⟨p,hp,h,hq⟩
    simp [primes, hq]
  · simp [primes, h]

noncomputable def ordered (m : ℕ) :=
  ((Icc 3 (m-3)).filter fun p => p.Prime ∧ (m-p).Prime).card

theorem to_pairs (m : ℕ) :
    pairMass primes m ≤ (ordered m : ℝ) * (Real.log (m:ℝ))^2 := by
  unfold pairMass ordered
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_le_sum fun x hx => ?_
  have hx' : x ≤ m := by have := (mem_Icc.mp hx).2; omega
  by_cases hp : x.Prime
  · by_cases hq : (m-x).Prime
    · simp only [primes, hp, hq, and_self, ↓reduceIte, sq]
      have l₁ := Real.log_nonneg (show (1:ℝ) ≤ (m-x:ℕ) by exact_mod_cast hq.one_le)
      have l₂ := Real.log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast hp.one_le.trans hx')
      exact mul_le_mul (Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hx'))
        (Real.log_le_log (by exact_mod_cast hq.pos) (by exact_mod_cast Nat.sub_le m x)) l₁ l₂
    · simp [primes, hq]
  · simp [primes, hp]

/- A pointwise comparison with a small error feeds two short-window bounds.
    No inference of pointwise positivity is made from the mean square. -/
open scoped Classical in
theorem local_pair_bounds (f : ℕ → ℝ) (hs : short f)
    (hw : eventuallyEven fun n =>
      543/500 * (n : ℝ) ≤ pairMass primes n + 4 * n * f n) :
    eventuallyEven (fun n =>
      let H := Nat.sqrt n
      let bad := (range H).filter fun j => ¬ good (n+2*j)
      let weak := (range H).filter fun j =>
        let m := n+2*j
        (ordered m : ℝ) * (Real.log (m:ℝ))^2 < (m:ℝ)
      (bad.card : ℝ) * Real.log n ≤ 14 * (H:ℝ) ∧
      (weak.card : ℝ) * Real.log n ≤ 2164 * (H:ℝ)) := by
  obtain ⟨N,hN,h⟩ := hs
  obtain ⟨K,_,hk⟩ := hw
  refine ⟨max N K, hN.trans (le_max_left _ _), ?_⟩
  intro n hn he
  have hNn := (le_max_left _ _).trans hn
  have hn40 := hN.trans hNn
  have hmass (j : ℕ) : 543/500 * ((n+2*j:ℕ) : ℝ) ≤
      pairMass primes (n+2*j) + 4 * ((n+2*j:ℕ) : ℝ) * f (n+2*j) :=
    hk _ ((le_max_right _ _).trans (hn.trans (Nat.le_add_right _ _)))
      (he.add (even_two_mul j))
  constructor
  · refine event_bound hn40 (h n hNn he) (filter_subset _ _) (by norm_num) ?_
    intro j hj
    have h0 := mass_zero (m := n+2*j) (mem_filter.mp hj).2
    have hjpos : (0 : ℝ) < (↑(n+2*j : ℕ) : ℝ) := by exact_mod_cast (show 0 < n+2*j by omega)
    have hf : 543/2000 ≤ f (n+2*j) := by
      apply le_of_mul_le_mul_left _ hjpos
      linarith only [hmass j, h0]
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 543/2000) hf 2]
  · refine event_bound hn40 (h n hNn he) (filter_subset _ _) (by norm_num) ?_
    intro j hj
    have hlt : pairMass primes (n+2*j) < ((n+2*j:ℕ) : ℝ) :=
      lt_of_le_of_lt (to_pairs _) (mem_filter.mp hj).2
    have hjpos : (0 : ℝ) < (↑(n+2*j : ℕ) : ℝ) := by exact_mod_cast (show 0 < n+2*j by omega)
    have hf : 43/2000 ≤ f (n+2*j) := by
      apply le_of_mul_le_mul_left _ hjpos
      linarith only [hmass j, hlt]
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 43/2000) hf 2]


end GoldbachSpikeStudy

open GoldbachSpikeStudy in
theorem Conjectures.Local.SpikeBridge : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let win (n : ℕ) := Finset.range (Nat.sqrt n)
  let G (f : ℕ → ℝ) (n : ℕ) := ∑ j ∈ win n, (f (n+2*j))^2
  let A (f : ℕ → ℝ) (n : ℕ) := (win n).filter fun j => (1/16:ℝ) ≤ f (n+2*j)
  let Short (f : ℕ → ℝ) := Ev fun n => G f n ≤ (n.sqrt:ℝ)/Real.log n
  let C (f : ℕ → ℝ) := Ev fun n => G f n < (n.sqrt:ℝ)/1024 ∧
    ((1/8:ℝ) < f n → n.sqrt ≤ 4 * (A f n).card)
  let Rows (H : ℕ) (s : Finset ℕ) (i : ℕ) := s.image fun a => (i + a) % H
  let Cheap (f : ℕ → ℝ) (n : ℕ) :=
    ∃ (b q : ℕ) (M E : ℕ → ℕ → ℤ) (B : Finset ℕ), B ⊆ win n ∧
      (∀ i ∈ win n, ∃ c : ℕ → ℤ, ∀ j ∈ win n,
        (2 : ℤ)^(b+q+1) ∣ M i j - ∑ k ∈ B, c k * M k j) ∧
      512 * (B.card : ℝ) ≤ Real.log n ∧
      2 * (∑ j ∈ win n, ∑ i ∈ win n,
        ((if j ∈ Rows n.sqrt (A f n) i then (2 : ℤ)^b else 0)
          - M i j - 2^(b+q+1)*E i j).natAbs^2) ≤ n.sqrt
  exact (∀ D : ℕ → ℝ, let f := fun m => max (0:ℝ) (-D m / (m:ℝ))
         Short f →
         (Ev fun n => G f n < (n.sqrt:ℝ)/1024) ∧
         (C f ↔ Ev fun n => -(1/8:ℝ)*n ≤ D n) ∧
         (C f ↔ Ev fun n => (1/8:ℝ) < f n → n.sqrt ≤ 4 * (A f n).card) ∧
         (C f ↔ Ev fun n => (1/8:ℝ) < f n →
           256*(n.sqrt:ℝ) ≤ ((A f n).card + (3:ℝ)) * Real.log n) ∧
         (C f ↔ Ev fun n => (1/8:ℝ) < f n → Cheap f n)) ∧
        ∃ f : ℕ → ℝ, (∀ m, 0 ≤ f m ∧ f m ≤ 1) ∧ Short f ∧ ¬ C f) := by
  classical
  intro Ev win G A Short C Rows Cheap
  refine ⟨?_,scalar_barrier⟩
  intro D f hs
  have h : short (lossOf D) := hs
  refine ⟨to_budget h, (exact_equivalence h).trans (cap_iff_budget D),
    (cascade_equiv h).symm, thin_test h, ?_⟩
  constructor
  · intro hC
    obtain ⟨N,hN,hc⟩ := (exact_equivalence h).mp hC
    exact ⟨N,hN,fun n hn he hp => ((hc n hn he).not_gt hp).elim⟩
  · exact cap_of_price h
