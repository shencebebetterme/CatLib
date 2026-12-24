/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:59:02 +08:00
-/
module

public import CatLib.LinearAlgebra.SchattenInterpolation
public import CatLib.LinearAlgebra.TraceFourier

/-! # Hausdorff–Young for tracial Fourier transforms

Interpolate the endpoint bound and Plancherel. In reciprocal
exponents the power of the endpoint constant is `2a - 1`.
-/

@[expose] public section
noncomputable section
namespace CatLib.TraceFourier
open WeightedLp
attribute [local irreducible] IsPositiveTrace.schatten
variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    {t : A →ₗ[ℂ] ℂ} {u : B →ₗ[ℂ] ℂ} {T : TraceFourier t u} {C a : ℝ}

theorem Bound.hausdorff_young (h : T.Bound C) (hC : 0 ≤ C)
    (ha : a ∈ Set.Icc (1/2 : ℝ) 1) (x : A) :
    T.target.schatten (1-a) (T.transform x) ≤ C ^ (2*a-1) * T.source.schatten a x := by
  have m : 2*a-1 ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> linarith [ha.1,ha.2]
  have e := T.source.interpolate T.target T.transform.toLinearMap m (a := 1/2)
    (r := 1/2) (b := 1) (s := 0) (by norm_num) (by simp) (by norm_num) (by simp)
    zero_le_one hC (fun y => (T.isometry y).le.trans_eq (one_mul _).symm) h x
  rw [show interp (2*a-1) (1/2) 0 = 1-a by unfold interp; ring,
    show interp (2*a-1) (1/2) 1 = a by unfold interp; ring,Real.one_rpow,one_mul] at e
  exact e

theorem hausdorff_young (h : T.Bound 1)
    (ha : a ∈ Set.Icc (1/2 : ℝ) 1) (x : A) :
    T.target.schatten (1-a) (T.transform x) ≤ T.source.schatten a x :=
  (h.hausdorff_young zero_le_one ha x).trans_eq (by rw [Real.one_rpow,one_mul])

end CatLib.TraceFourier
