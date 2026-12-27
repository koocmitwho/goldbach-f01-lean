import GoldbachLocal.GramPowers
import GoldbachLocal.DivisorMoment

-- SPDX-License-Identifier: Apache-2.0
namespace GoldbachLocal.High
open Finset
open scoped ComplexConjugate
noncomputable section

abbrev Label := Σ _ : ℕ, ℕ

def grid (Q : ℕ) : Finset Label := (Icc 1 Q).sigma (fun q => range q)
def phase (x : ℝ) := Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
def basis (i : Label) (u : ℕ) := phase (-(u:ℝ)*(i.2/(i.1:ℝ)))
def base (q u v : ℕ) : ℂ :=
  Complex.exp ((((v:ℂ)-u)/q) * (2*Real.pi*Complex.I))
def coeff (Q : ℕ) (c : Label → ℂ) (h : ℕ) :=
  ∑ i ∈ grid Q, c i * phase (-(h:ℝ)*(i.2/(i.1:ℝ)))

lemma phase_conj (t : ℝ) : conj (phase t) = phase (-t) := by
  unfold phase
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma gram_phase (Q : ℕ) (c : Label → ℂ) (u v : ℕ) :
    gram (grid Q) c basis u v =
      ∑ i ∈ grid Q, c i * phase (((v:ℝ)-u)*(i.2/(i.1:ℝ))) := by
  refine sum_congr rfl fun i _ => ?_
  unfold basis
  rw [mul_assoc,phase_conj,← phase_add]
  congr 2
  ring

lemma basis_power (q a u v : ℕ) :
    phase (((v:ℝ)-u)*(a/(q:ℝ))) = base q u v ^ a := by
  unfold phase base
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem root_iff (q u v : ℕ) (hq : 1 ≤ q) :
    base q u v = 1 ↔ u % q = v % q := by
  have hq0 : (q:ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  change _ ↔ u ≡ v [MOD q]
  rw [base, Complex.exp_eq_one_iff, Nat.modEq_iff_dvd]
  constructor
  · rintro ⟨z,hz⟩
    have h := mul_right_cancel₀ Complex.two_pi_I_ne_zero hz
    have he : (v:ℂ)-u = (q:ℂ)*z := by
      rw [div_eq_iff hq0,mul_comm] at h
      exact h
    exact ⟨z,by exact_mod_cast he⟩
  · rintro ⟨z,hz⟩
    have he : (v:ℂ)-u = (q:ℂ)*z := by exact_mod_cast hz
    refine ⟨z,?_⟩
    rw [he,mul_div_cancel_left₀ _ hq0]

lemma base_period (q u v : ℕ) (hq : 1 ≤ q) : base q u v ^ q = 1 := by
  have hq0 : (q:ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  unfold base
  rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I ((v:ℤ)-u)]
  congr 1
  push_cast
  field_simp

lemma complete_period (A : ℝ) (q u v : ℕ) (hq : 1 ≤ q) :
    (∑ a ∈ range q, ((A/(q:ℝ):ℝ):ℂ)*phase (((v:ℝ)-u)*(a/(q:ℝ)))) =
      if u%q=v%q then (A:ℂ) else 0 := by
  simp_rw [basis_power]
  rw [← mul_sum]
  by_cases h : u%q=v%q
  · have hq0 : (q:ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    rw [ite_eq_left h,(root_iff q u v hq).mpr h]
    simp only [one_pow,sum_const,card_range,nsmul_eq_mul,mul_one]
    push_cast
    field_simp
  · have hn : base q u v ≠ 1 := mt (root_iff q u v hq).mp h
    have hg := geom_sum_mul (base q u v) q
    rw [base_period q u v hq, sub_self] at hg
    rw [ite_eq_right h, (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hn), mul_zero]

theorem positive_grid (Q u v : ℕ) (A : ℝ) :
    gram (grid Q) (fun i => ((A/(i.1:ℝ):ℝ):ℂ)) basis u v =
      ((mods Q u v).card:ℂ)*A := by
  rw [gram_phase, grid, sum_sigma,mods, ← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun q hq => ?_
  exact complete_period A q u v (mem_Icc.mp hq).1

theorem lag_shift (Q : ℕ) (c : Label → ℂ) (h w : ℕ) :
    gram (grid Q) c basis h 0 = gram (grid Q) c basis (h+w) w := by
  rw [gram_phase,gram_phase]
  refine sum_congr rfl fun i _ => ?_
  push_cast
  rw [show (w:ℝ)-(h+w) = 0-h by ring]

theorem lag_zero (Q : ℕ) (c : Label → ℂ) (h : ℕ) :
    gram (grid Q) c basis h 0 = coeff Q c h := by
  simp only [gram_phase, coeff, Nat.cast_zero,zero_sub]

theorem grid_moment (Q H k : ℕ) (A L : ℝ) (c : Label → ℂ) (hA : 0 ≤ A)
    (hL : 0 ≤ L) (hm : Q^(k*2) ≤ 2*(H+1))
    (hdiv : ∀ d ∈ Icc 1 (Q^(k*2)), (d.divisors.card:ℝ)^(k*2) ≤ L)
    (hlog : 1+Real.log ((Q^(k*2):ℕ):ℝ) ≤ L)
    (hc : ∀ i ∈ grid Q, ‖c i‖ ≤ A/(i.1:ℝ)) :
    (∑ h ∈ range (H+1), ‖coeff Q c h‖^(k*2)) ≤
      8*((H:ℝ)+1)*A^(k*2)*L^2 := by
  let M := 2*(H+1)
  let s := k*2
  have h₀ := lag_embedding H (fun u v => ‖gram (grid Q) c basis u v‖^s)
    (fun _ _ => by positivity) (fun h w => by rw [lag_shift Q c h w])
  simp_rw [lag_zero] at h₀
  have h₁ := h₀.trans (compare_moment (grid Q) (range M) basis c (fun i => A/(i.1:ℝ)) hc k)
  simp_rw [positive_grid, norm_mul, Complex.norm_natCast, Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hA, mul_pow, ← sum_mul] at h₁
  have h₂ := divisor_moment Q s M hm L hL hdiv
  have h₃ : (∑ u ∈ range M, ∑ v ∈ range M, ((mods Q u v).card:ℝ)^s) ≤ 2*(M:ℝ)^2*L*L :=
    h₂.trans (mul_le_mul_of_nonneg_left hlog (by positivity))
  apply le_of_mul_le_mul_left _ (show 0 < (H:ℝ)+1 by positivity)
  refine (h₁.trans (mul_le_mul_of_nonneg_right h₃ (by positivity))).trans_eq ?_
  unfold M
  push_cast
  ring

end
end GoldbachLocal.High
