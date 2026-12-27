import GoldbachLocal.ArcCore

-- SPDX-License-Identifier: Apache-2.0
/- Local consequences of algebraic independence of prime logarithms.
   The original wheel residual occurs before the moving minor arc cutoff.
   These are exact rank and nonvanishing statements, with no quantitative
   lower bound on an oscillatory integral. -/
namespace GoldbachLocal.LogSpectrum
open Finset Polynomial
noncomputable section

abbrev K := algebraicClosure ℚ ℂ

def family : Option Nat.Primes → ℂ :=
  fun i => Option.elim i (Real.pi : ℂ) (fun p => ↑(Real.log (p.val:ℝ)))

def input : Prop := AlgebraicIndependent K family
def p3 : Option Nat.Primes := some ⟨3,by decide⟩
def rest : Subalgebra K ℂ := Algebra.adjoin K (family '' {p3}ᶜ)

lemma special (h : input) : Transcendental rest (family p3) := by
  exact (show AlgebraicIndependent K family from h).transcendental_adjoin
    (s:={p3}ᶜ) (by simp)

lemma apart (h : input) : family p3 ∉ rest := by
  intro ha
  exact special h (isAlgebraic_algebraMap (⟨family p3,ha⟩ : rest))

lemma constants {w : ℂ} (hw : w ∈ K) : w ∈ rest :=
  rest.algebraMap_mem (⟨w,hw⟩ : K)

lemma rational_model (k : ℕ) : (model k:ℂ) ∈ rest := by
  apply constants
  unfold model
  split
  · push_cast
    exact div_mem (by norm_num) (by norm_num)
  · simp

def residual (x : ℕ) : ℂ := ((pr x-model x:ℝ):ℂ)

lemma first_log : residual 3 = family p3 := by
  have h3 : Nat.Prime 3 := by decide
  have hc : ¬ Nat.Coprime 3 30 := by decide
  change ((pr 3 - model 3 : ℝ) : ℂ) = ((Real.log (↑(3:ℕ) : ℝ)) : ℂ)
  simp only [pr,model,ite_eq_left h3,ite_eq_right hc,sub_zero]

lemma other_log (k : ℕ) (hk : k ≠ 3) : residual k ∈ rest := by
  unfold residual
  rw [Complex.ofReal_sub]
  refine rest.sub_mem ?_ (rational_model k)
  unfold pr
  split
  next hp =>
    apply Algebra.subset_adjoin
    refine ⟨some ⟨k,hp⟩,?_,rfl⟩
    intro e
    have eq : (some (⟨k,hp⟩:Nat.Primes)) = p3 := e
    exact hk (congrArg Subtype.val (Option.some.inj eq))
  next => simp

/-- For every algebraic nonzero point w the actual residual polynomial
    cannot vanish. The coefficient of log 3 occurs exactly once. -/
theorem nonzero_polynomial (h : input) (n : ℕ) (hn : 6 ≤ n) {w : ℂ}
    (ha : w ∈ K) (hw : w ≠ 0) :
    (∑ x ∈ Icc 3 (n-3), residual x * w^x) ≠ 0 := by
  intro h0
  have h3 : 3 ∈ Icc 3 (n-3) := mem_Icc.mpr ⟨le_rfl,by omega⟩
  rw [← add_sum_erase _ _ h3, first_log] at h0
  let s := ∑ x ∈ (Icc 3 (n-3)).erase 3, residual x * w^x
  have hs : s ∈ rest := by
    refine rest.sum_mem ?_
    intro x hx
    exact rest.mul_mem (other_log x (mem_erase.mp hx).1)
      (rest.pow_mem (constants ha) _)
  have hi : (w⁻¹)^3 ∈ rest := rest.pow_mem (constants (inv_mem ha)) _
  have he : family p3 = -s * (w⁻¹)^3 := by
    have hk : family p3 * w^3 = -s := eq_neg_of_add_eq_zero_left h0
    rw [← hk, mul_assoc, ← mul_pow, mul_inv_cancel₀ hw, one_pow, mul_one]
  exact apart h (he.symm ▸ rest.mul_mem (rest.neg_mem hs) hi)

theorem rational_sample (h : input) (n : ℕ) (hn : 6 ≤ n)
    (a : ℤ) (d : ℕ) (hd : 0 < d) :
    Z n ((a:ℝ)/d) ≠ 0 := by
  let t := (a:ℝ)/d
  let w := Complex.exp (2*(Real.pi:ℂ)*Complex.I*(t:ℂ))
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hpow : w^d = 1 := by
    unfold w t
    rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I a]
    congr 1
    push_cast
    field_simp
  have hK : w ∈ K := by
    apply mem_algebraicClosure_iff.mpr
    refine ⟨X^d - C 1, (monic_X_pow_sub_C (1:ℚ) hd.ne').ne_zero, ?_⟩
    simp [hpow]
  have he : Z n t = ∑ x ∈ Icc 3 (n-3), residual x * w^x := by
    unfold Z wave
    refine sum_congr rfl ?_
    intro x _
    unfold residual w
    rw [← Complex.exp_nat_mul]
    congr 2
    ring
  exact he.symm ▸ nonzero_polynomial h n hn hK (Complex.exp_ne_zero _)

/-- The pivot at x = 3 is moved onto the diagonal by a cyclic permutation.
    The interval of the original signal is retained, with zero elsewhere. -/
def sourceMatrix (n : ℕ) : Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.of fun i j =>
    let x := (j-i+3).val
    if x ∈ Icc 3 (n-3) then residual x else 0

lemma off_support {n : ℕ} [NeZero n] (i j : ZMod n) (h : i ≠ j) :
    sourceMatrix n i j ∈ rest := by
  have hx : (j-i+3).val ≠ 3 := by
    intro e
    have he := ZMod.natCast_zmod_val (j-i+3)
    rw [e,Nat.cast_ofNat] at he
    exact h (sub_eq_zero.mp (add_right_cancel
      (show j-i+3 = 0+(3:ZMod n) by rw [zero_add]; exact he.symm))).symm
  unfold sourceMatrix
  simp only [Matrix.of_apply]
  split
  · exact other_log _ hx
  · exact rest.zero_mem

lemma diagonal {n : ℕ} [NeZero n] (hn : 6 ≤ n) (i : ZMod n) :
    sourceMatrix n i i = family p3 := by
  have h3 : (3:ZMod n).val = 3 := by
    simpa only [Nat.cast_ofNat] using (ZMod.val_natCast_of_lt (show 3 < n by omega))
  have hw : (3:ℕ) ∈ Icc 3 (n-3) := mem_Icc.mpr ⟨le_rfl,by omega⟩
  simp only [sourceMatrix,Matrix.of_apply,sub_self,zero_add,h3,ite_eq_left hw,first_log]

theorem determinant_ne_zero (h : input) {n : ℕ} [NeZero n] (hn : 6 ≤ n) :
    (sourceMatrix n).det ≠ 0 := by
  let x := family p3
  let Z := sourceMatrix n
  let B := Matrix.scalar (ZMod n) x - Z
  have hb (i j : ZMod n) : B i j ∈ rest := by
    by_cases e : i = j
    · subst j
      simp [B,Z,x,diagonal hn]
    · simpa [B, Z, Matrix.scalar_apply, Matrix.diagonal_apply, e] using
        rest.neg_mem (off_support i j e)
  let A : Matrix (ZMod n) (ZMod n) rest := Matrix.of fun i j => ⟨B i j,hb i j⟩
  have he : A.map (algebraMap rest ℂ) = B := by ext; rfl
  have hp : Polynomial.aeval x A.charpoly ≠ 0 := fun h0 =>
    A.charpoly_monic.ne_zero (transcendental_iff.mp (special h) _ h0)
  rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, he, Matrix.eval_charpoly] at hp
  unfold B at hp
  rw [sub_sub_cancel] at hp
  exact hp

theorem full_rank (h : input) {n : ℕ} [NeZero n] (hn : 6 ≤ n) :
    (sourceMatrix n).rank = n ∧ (sourceMatrix n * sourceMatrix n).rank = n := by
  have hdet := determinant_ne_zero h hn
  have hm : (sourceMatrix n * sourceMatrix n).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hdet hdet
  simp only [Matrix.rank_of_det_ne_zero hdet, Matrix.rank_of_det_ne_zero hm, ZMod.card, and_self]

end
end GoldbachLocal.LogSpectrum
