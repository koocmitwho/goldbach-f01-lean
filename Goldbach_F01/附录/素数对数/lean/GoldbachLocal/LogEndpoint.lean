import GoldbachLocal.LogSpectrum
import Conjectures.Goldbach.OaiDec12B13AlgebraicindependentPiPrimelogs

-- SPDX-License-Identifier: Apache-2.0
namespace GoldbachLocal.LogSpectrum

theorem verified_independence : input :=
  Conjectures.Goldbach.OaiDec12B13AlgebraicindependentPiPrimelogs

theorem all_rational_samples (n : ℕ) (hn : 6 ≤ n) (a : ℤ) (d : ℕ) (hd : 0 < d) :
    Z n ((a:ℝ)/d) ≠ 0 :=
  rational_sample verified_independence n hn a d hd

theorem exact_rank {n : ℕ} [NeZero n] (hn : 6 ≤ n) :
    (sourceMatrix n).rank = n ∧ (sourceMatrix n * sourceMatrix n).rank = n :=
  full_rank verified_independence hn

end GoldbachLocal.LogSpectrum
