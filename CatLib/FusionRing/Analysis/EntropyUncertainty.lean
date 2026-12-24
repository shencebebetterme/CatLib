/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:37:09 +08:00
-/
module

public import CatLib.LinearAlgebra.HirschmanBeckner
public import CatLib.LinearAlgebra.HausdorffEquality
public import CatLib.FusionRing.Analysis.SchurBishift

/-! # Entropy and equality in the Fourier inequalities

Liu–Palcoux–Wu, Theorem 4.9, Remark 4.10 and Theorems 6.12,
6.20. The equality statements are for nonzero vectors. We write
`a = 1/t` and apply the Fourier transform on the left of 6.20.
The dual Young assumption in 6.20 can be weakened to dual Schur.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open Real
open scoped Classical
attribute [local irreducible] IsPositiveTrace.schatten IsPositiveTrace.entropy IsPositiveTrace.size lpNorm
set_option maxHeartbeats 110000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    [FiniteDimensional ℂ A] (P : FusionBialgebra I A)
local notation "s" => P.trace_positive.schatten

theorem hirschman_beckner_bound (h : P.transform.Bound 1) (x : I → ℂ) :
    -4 * P.lpNorm (1/2) x ^ 2 * log (P.lpNorm (1/2) x) ≤
      P.integral_positive.entropy x + P.trace_positive.entropy (P.fourier x) := by
  rw [← P.function_norm (by norm_num)]
  exact TraceFourier.hirschman_beckner h x

theorem hirschman_beckner (m : P.weights.Multiplicative) (x : I → ℂ) :
    -4 * P.lpNorm (1/2) x ^ 2 * log (P.lpNorm (1/2) x) ≤
      P.integral_positive.entropy x + P.trace_positive.entropy (P.fourier x) :=
  P.hirschman_beckner_bound (P.bound_of_multiplicative m) x

theorem dual_hirschman_beckner (m : P.weights.Multiplicative) (x : A) :
    -4 * s (1/2) x ^ 2 * log (s (1/2) x) ≤
      P.trace_positive.entropy x + P.integral_positive.entropy (P.dualFourier x) :=
  TraceFourier.hirschman_beckner (P.dual_bound zero_le_one (P.bound_of_multiplicative m)) x

variable {P} {x : I → ℂ}

theorem entropy_iff_minimizer (h : P.transform.Bound 1) (n : x ≠ 0) :
    P.integral_positive.entropy x + P.trace_positive.entropy (P.fourier x) =
      -4 * P.lpNorm (1/2) x ^ 2 * log (P.lpNorm (1/2) x) ↔ P.Minimizer x := by
  rw [← P.function_norm (by norm_num),Minimizer,← P.function_size]
  exact TraceFourier.entropy_iff h n

theorem entropy_extremizers (m : P.weights.Multiplicative) (n : x ≠ 0) :
    List.TFAE [P.integral_positive.entropy x + P.trace_positive.entropy (P.fourier x) =
      -4 * P.lpNorm (1/2) x ^ 2 * log (P.lpNorm (1/2) x),P.Minimizer x,
      P.transform.Extremal x] := by
  have h := P.bound_of_multiplicative m
  tfae_have 1 ↔ 2 := entropy_iff_minimizer h n
  tfae_have 2 ↔ 3 := minimizer_iff_extremal h n
  tfae_finish

theorem hausdorff_young_iff_minimizer (h : P.transform.Bound 1) (n : x ≠ 0)
    {a : ℝ} (ha : a ∈ Set.Ioo (1/2 : ℝ) 1) :
    s (1-a) (P.fourier x) = P.lpNorm a x ↔ P.Minimizer x := by
  rw [← P.function_norm ⟨by linarith [ha.1],ha.2.le⟩,Minimizer,← P.function_size]
  exact TraceFourier.hausdorff_young_iff h n ha

theorem Minimizer.norm (e : P.Minimizer x) (h : P.transform.Bound 1)
    {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    s (1-a) (P.fourier x) = P.lpNorm a x := by
  rw [← P.function_norm ha]
  rw [Minimizer,← P.function_size] at e
  exact TraceFourier.hausdorff_young_of_support h (x := x) e ha

theorem hausdorff_young_extremizers (h : P.transform.Bound 1) (n : x ≠ 0) :
    List.TFAE [∃ a ∈ Set.Ioo (1/2 : ℝ) 1, s (1-a) (P.fourier x) = P.lpNorm a x,
      ∀ a ∈ Set.Icc (1/2 : ℝ) 1, s (1-a) (P.fourier x) = P.lpNorm a x,P.Minimizer x] := by
  tfae_have 1 → 3 := by
    rintro ⟨a,ha,e⟩
    exact (hausdorff_young_iff_minimizer h n ha).mp e
  tfae_have 3 → 2 := fun e _ ha => e.norm h ⟨by linarith [ha.1],ha.2⟩
  tfae_have 2 → 1 := fun e => ⟨3/4,by norm_num,e _ (by norm_num)⟩
  tfae_finish

theorem DualSchur.hausdorff_young_bishift (h : P.DualSchur) (n : x ≠ 0) :
    List.TFAE [∃ a ∈ Set.Ioo (1/2 : ℝ) 1, s (1-a) (P.fourier x) = P.lpNorm a x,
      ∀ a ∈ Set.Icc (1/2 : ℝ) 1, s (1-a) (P.fourier x) = P.lpNorm a x,∃ b, P.Bishift b x] := by
  rw [← h.minimizer_iff_bishift]
  exact hausdorff_young_extremizers h.bound n

theorem DualYoung.hausdorff_young_bishift (h : P.DualYoung) (n : x ≠ 0) :
    List.TFAE [∃ a ∈ Set.Ioo (1/2 : ℝ) 1, s (1-a) (P.fourier x) = P.lpNorm a x,
      ∀ a ∈ Set.Icc (1/2 : ℝ) 1, s (1-a) (P.fourier x) = P.lpNorm a x,∃ b, P.Bishift b x] :=
  (P.dualSchur_of_young h).hausdorff_young_bishift n

end CatLib.FusionBialgebra
