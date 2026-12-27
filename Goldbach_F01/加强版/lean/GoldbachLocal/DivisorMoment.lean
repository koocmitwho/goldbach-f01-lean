import Mathlib

-- SPDX-License-Identifier: Apache-2.0
/- Positive-frequency majorant. Repetition of moduli, the empty tuple
   and the zero difference are included in the finite counts. -/
namespace GoldbachLocal.High
open Finset
noncomputable section

def mods (Q u v : ℕ) : Finset ℕ :=
  (Icc 1 Q).filter fun q => u % q = v % q

lemma joint_dvd (s : ℕ) (f : Fin s → ℕ) (u v : ℕ)
    (h : ∀ i, u % f i = v % f i) :
    u % (univ.lcm f) = v % (univ.lcm f) := by
  change u ≡ v [MOD univ.lcm f]
  rcases le_total u v with hle|hle
  · apply (Nat.modEq_iff_dvd' hle).mpr
    exact lcm_dvd (fun i _ => (Nat.modEq_iff_dvd' hle).mp (h i))
  · apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' hle).mpr
    exact lcm_dvd (fun i _ => (Nat.modEq_iff_dvd' hle).mp (h i).symm)

theorem divisor_tuples (Q s u v : ℕ) :
    (mods Q u v).card^s ≤ ∑ d ∈ mods (Q^s) u v, d.divisors.card^s := by
  let B := Fintype.piFinset fun _ : Fin s => mods Q u v
  let P := fun d : ℕ => Fintype.piFinset fun _ : Fin s => d.divisors
  have sub : B ⊆ (mods (Q^s) u v).biUnion P := by
    intro f hf
    have hn : ∀ i, f i ∈ mods Q u v := Fintype.mem_piFinset.mp hf
    have hlo : ∀ i, 1 ≤ f i := fun i => (mem_Icc.mp (mem_filter.mp (hn i)).1).1
    have hhi : ∀ i, f i ≤ Q := fun i => (mem_Icc.mp (mem_filter.mp (hn i)).1).2
    have hm : ∀ i, u % f i = v % f i := fun i => (mem_filter.mp (hn i)).2
    let d := univ.lcm f
    have hd : d ≠ 0 := lcm_ne_zero_iff.mpr (fun i _ => (show 0 < f i from hlo i).ne')
    have hb : d ≤ Q^s := by
      have hp : 0 < ∏ i, f i := prod_pos fun i _ => hlo i
      refine (Nat.le_of_dvd hp (lcm_dvd_prod univ f)).trans ?_
      exact (prod_le_prod (g:=fun _ => Q) (fun i _ => hhi i)).trans_eq (by simp)
    refine mem_biUnion.mpr ⟨d,mem_filter.mpr
      ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hd,hb⟩,joint_dvd s f u v hm⟩,?_⟩
    exact Fintype.mem_piFinset.mpr fun i =>
      Nat.mem_divisors.mpr ⟨dvd_lcm (mem_univ i),hd⟩
  have h := (card_le_card sub).trans card_biUnion_le
  simpa only [B,P,Fintype.card_piFinset_const] using h

def residueClass (d M v : ℕ) :=
  (range M).filter fun u => u % d = v % d

lemma residue_count (d M v : ℕ) :
    (residueClass d M v).card ≤ M/d + 1 := by
  let e := fun u : ℕ => u/d
  have sub : (residueClass d M v).image e ⊆ range (M/d+1) := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hu).1).le))
  have hi : Set.InjOn e (↑(residueClass d M v) : Set ℕ) := by
    intro i h j h' he
    have hrs := (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm
    change i/d = j/d at he
    have hh := Nat.mod_add_div i d
    rw [hrs,he,Nat.mod_add_div] at hh
    exact hh.symm
  simpa only [card_range,card_image_of_injOn hi] using card_le_card sub

theorem divisor_sum_column (Q s M v : ℕ) :
    (∑ u ∈ range M, (mods Q u v).card^s) ≤
      ∑ d ∈ Icc 1 (Q^s), (M/d+1)*d.divisors.card^s := by
  refine (sum_le_sum (fun u _ => divisor_tuples Q s u v)).trans ?_
  simp only [mods, sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun d _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (residue_count d M v)

theorem residue_price {d M : ℕ} (hd : 1 ≤ d) (hm : d ≤ M) :
    ((M/d+1:ℕ):ℝ) ≤ 2*M*(d:ℝ)⁻¹ := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [← div_eq_mul_inv,le_div_iff₀ hd']
  exact_mod_cast (show (M/d+1)*d ≤ 2*M by
    rw [Nat.add_mul, one_mul,two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self M d) hm)

theorem divisor_moment (Q s M : ℕ) (hM : Q^s ≤ M)
    (A : ℝ) (hA : 0 ≤ A)
    (ha : ∀ d ∈ Icc 1 (Q^s), (d.divisors.card:ℝ)^s ≤ A) :
    (∑ u ∈ range M, ∑ v ∈ range M, ((mods Q u v).card:ℝ)^s) ≤
      2*(M:ℝ)^2*A*(1+Real.log ((Q^s:ℕ):ℝ)) := by
  have hcol (v : ℕ) :
      (∑ u ∈ range M, ((mods Q u v).card:ℝ)^s) ≤
        2*M*A*(1+Real.log ((Q^s:ℕ):ℝ)) := by
    have hr : (∑ u ∈ range M, ((mods Q u v).card:ℝ)^s) ≤
        ∑ d ∈ Icc 1 (Q^s), ((M/d+1:ℕ):ℝ)*(d.divisors.card:ℝ)^s := by
      exact_mod_cast divisor_sum_column Q s M v
    refine hr.trans ?_
    have hs : (∑ d ∈ Icc 1 (Q^s), (d:ℝ)⁻¹) ≤ 1+Real.log ((Q^s:ℕ):ℝ) := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
        Rat.cast_natCast] using harmonic_le_one_add_log (Q^s)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*M*A by positivity))
    rw [mul_sum]
    refine sum_le_sum fun d hd => ?_
    obtain ⟨hd1,hd2⟩ := mem_Icc.mp hd
    refine (mul_le_mul (residue_price hd1 (hd2.trans hM)) (ha d hd)
      (by positivity) (by positivity)).trans_eq ?_
    ring
  rw [sum_comm]
  refine (sum_le_sum (g := fun _ => 2*M*A*(1+Real.log ((Q^s:ℕ):ℝ))) (fun v _ => hcol v)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  ring

end
end GoldbachLocal.High
