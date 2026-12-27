import Mathlib

-- SPDX-License-Identifier: Apache-2.0
/- A finite tensor-power comparison for complex weighted outer products.
   Positive Gram coefficients permit majorization after expansion. -/
namespace GoldbachLocal.High
open Finset
open scoped ComplexConjugate
noncomputable section

variable {ι : Type}

def gram (s : Finset ι) (c : ι → ℂ) (v : ι → ℕ → ℂ) (u w : ℕ) : ℂ :=
  ∑ i ∈ s, c i * v i u * conj (v i w)

lemma swap_four {β : Type} (s : Finset ι) (t : Finset β) (f : β → β → ι → ι → ℝ) :
    (∑ u ∈ t, ∑ w ∈ t, ∑ i ∈ s, ∑ j ∈ s, f u w i j) =
      ∑ i ∈ s, ∑ j ∈ s, ∑ u ∈ t, ∑ w ∈ t, f u w i j := by
  calc
    _ = ∑ e ∈ t ×ˢ t, ∑ a ∈ s ×ˢ s, f e.1 e.2 a.1 a.2 := by simp only [sum_product]
    _ = _ := by rw [sum_comm]; simp only [sum_product]

lemma norm_square (z : ℂ) : ‖z‖^2 = (z * conj z).re := by
  rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma gram_total (s : Finset ι) (t : Finset ℕ) (c : ι → ℂ) (v : ι → ℕ → ℂ) :
    (∑ u ∈ t, ∑ w ∈ t, ‖gram s c v u w‖^2) =
      ∑ i ∈ s, ∑ j ∈ s,
        (c i * conj (c j)).re * ‖∑ u ∈ t, v i u * conj (v j u)‖^2 := by
  let F := fun (u w : ℕ) (i j : ι) =>
    c i * v i u * conj (v i w) * conj (c j * v j u * conj (v j w))
  have hp (u w : ℕ) :
      ‖gram s c v u w‖^2 = ∑ i ∈ s, ∑ j ∈ s, (F u w i j).re := by
    rw [norm_square,gram,map_sum,sum_mul_sum,Complex.re_sum]
    exact sum_congr rfl fun _ _ => Complex.re_sum _ _
  simp_rw [hp]
  rw [swap_four s t (fun u w i j => (F u w i j).re)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  let z := ∑ u ∈ t, v i u * conj (v j u)
  have hF : (∑ u ∈ t, ∑ w ∈ t, F u w i j) = (c i * conj (c j)) * (z * conj z) := by
    unfold z
    rw [map_sum, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun w _ => ?_
    simp only [F,map_mul,starRingEnd_self_apply]
    ring
  simp_rw [← Complex.re_sum]
  rw [hF, Complex.mul_conj', ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]

theorem compare_gram (s : Finset ι) (t : Finset ℕ) (v : ι → ℕ → ℂ)
    (c : ι → ℂ) (d : ι → ℝ) (hd : ∀ i ∈ s, ‖c i‖ ≤ d i) :
    (∑ u ∈ t, ∑ w ∈ t, ‖gram s c v u w‖^2) ≤
      ∑ u ∈ t, ∑ w ∈ t, ‖gram s (fun i => (d i:ℂ)) v u w‖^2 := by
  rw [gram_total,gram_total]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have h := Complex.re_le_norm (c i * conj (c j))
  rw [norm_mul,RCLike.norm_conj] at h
  refine h.trans ?_
  simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_le_mul (hd i hi) (hd j hj) (norm_nonneg _) ((norm_nonneg _).trans (hd i hi))

def words (s : Finset ι) (k : ℕ) := Fintype.piFinset fun _ : Fin k => s
def powers (k : ℕ) (c : ι → ℂ) (i : Fin k → ι) : ℂ := ∏ j, c (i j)
def tensor (k : ℕ) (v : ι → ℕ → ℂ) (i : Fin k → ι) (u : ℕ) : ℂ := ∏ j, v (i j) u

theorem tensor_power (s : Finset ι) (c : ι → ℂ) (v : ι → ℕ → ℂ) (k u w : ℕ) :
    gram s c v u w ^ k = gram (words s k) (powers k c) (tensor k v) u w := by
  simp only [gram, Finset.sum_pow', words, powers, tensor, prod_mul_distrib, map_prod]

theorem compare_moment (s : Finset ι) (t : Finset ℕ) (v : ι → ℕ → ℂ)
    (c : ι → ℂ) (d : ι → ℝ) (hd : ∀ i ∈ s, ‖c i‖ ≤ d i) (k : ℕ) :
    (∑ u ∈ t, ∑ w ∈ t, ‖gram s c v u w‖^(k*2)) ≤
      ∑ u ∈ t, ∑ w ∈ t, ‖gram s (fun i => (d i:ℂ)) v u w‖^(k*2) := by
  let D := fun i : Fin k → ι => ∏ j, d (i j)
  have hm (i : Fin k → ι) (hi : i ∈ words s k) : ‖powers k c i‖ ≤ D i := by
    have hti : ∀ j, i j ∈ s := Fintype.mem_piFinset.mp hi
    unfold powers D
    rw [norm_prod]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hd _ (hti j))
  have he : powers k (fun i => (d i:ℂ)) = fun i => (D i:ℂ) := by
    funext i
    simp only [powers, D, Complex.ofReal_prod]
  simp_rw [pow_mul, ← norm_pow _ k, tensor_power _ _ _ k, he]
  exact compare_gram _ t _ _ _ hm

/-- Average signed lags u-w without extending the original window to
    negative targets. Each nonnegative h≤H has H+1 copies. -/
theorem lag_embedding (H : ℕ) (f : ℕ → ℕ → ℝ) (hf : ∀ u v, 0 ≤ f u v)
    (hshift : ∀ h w, f h 0 = f (h+w) w) :
    ((H:ℝ)+1)*(∑ h ∈ range (H+1), f h 0) ≤
      ∑ u ∈ range (2*(H+1)), ∑ w ∈ range (2*(H+1)), f u w := by
  let t := range (H+1)
  let s := range (2*(H+1))
  let e : ℕ × ℕ → ℕ × ℕ := fun p => (p.1+p.2,p.2)
  have inj : Set.InjOn e (↑(t ×ˢ t) : Set (ℕ × ℕ)) := by
    rintro ⟨i,j⟩ _ ⟨k,l⟩ _ h
    simp only [e,Prod.mk.injEq] at h ⊢
    omega
  have sub : (t ×ˢ t).image e ⊆ s ×ˢ s := by
    intro x hx
    obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp hx
    simp only [mem_product,t,s,mem_range,e] at h ⊢
    omega
  have hz := sum_le_sum_of_injOn (s := t ×ˢ t) (t := s ×ˢ s)
    (f := fun p => f p.1 0) (g := fun p => f p.1 p.2)
    e inj sub (fun p _ => (hshift p.1 p.2).le) (fun p _ _ => hf _ _)
  rw [sum_product,sum_product] at hz
  simpa only [t,s,sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one,
    ← mul_sum] using hz

end
end GoldbachLocal.High
