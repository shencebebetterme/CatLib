/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:52:16 +08:00
-/
module

public import CatLib.LieTheory.SkewAdjointRealForm
public import Mathlib.Algebra.Lie.Classical

/-! # The traceless skew-Hermitian real form of the special linear Lie algebra -/

@[expose] public section

namespace CatLib.LieTheory

open LieAlgebra Matrix Complex TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
variable (n : Type*) [Fintype n] [DecidableEq n]

/-- Restriction of the scalar field of the traceless complex matrix algebra. -/
instance specialLinearRealLieAlgebra : LieAlgebra ℝ (SpecialLinear.sl n ℂ) where
  lie_smul := by
    intro t x y
    apply Subtype.ext
    exact lie_smul t x.val y.val

/-- The traceless skew-Hermitian matrices as a real Lie subalgebra of `sl(n,ℂ)`. -/
def specialUnitaryLie : LieSubalgebra ℝ (SpecialLinear.sl n ℂ) :=
  (skewAdjointLie (A := Matrix n n ℂ)).comap
    ({ toLinearMap := (SpecialLinear.sl n ℂ).incl.toLinearMap.restrictScalars ℝ
       map_lie' := rfl } : SpecialLinear.sl n ℂ →ₗ⁅ℝ⁆ Matrix n n ℂ)

/-- The inclusion of the traceless skew-Hermitian matrices induces the complex
Lie equivalence `ℂ ⊗[ℝ] su(n) ≃ₗ⁅ℂ⁆ sl(n,ℂ)`. -/
noncomputable def complexifySpecialUnitaryEquiv :
    (ℂ ⊗[ℝ] specialUnitaryLie n) ≃ₗ⁅ℂ⁆ SpecialLinear.sl n ℂ := by
  let f := liftLieBaseChange (A := ℂ) (specialUnitaryLie n).incl
  have calcF (u v : specialUnitaryLie n) :
      f (1 ⊗ₜ[ℝ] u + I ⊗ₜ[ℝ] v) = u.val + I • v.val := by
    rw [map_add]
    change (1 : ℂ) • u.val + I • v.val = _
    rw [one_smul]
  let skew (u : specialUnitaryLie n) : skewAdjoint (Matrix n n ℂ) := ⟨u.val.val, u.property⟩
  apply LieEquiv.ofBijective f
  constructor
  · intro x y h
    obtain ⟨u, v, rfl⟩ := complexTensor_decompose x
    obtain ⟨a, b, rfl⟩ := complexTensor_decompose y
    rw [calcF, calcF] at h
    have eq := (bijective_skewAdjoint_decomposition (A := Matrix n n ℂ)).1
      (a₁ := (skew u, skew v)) (a₂ := (skew a, skew b)) (congrArg Subtype.val h)
    have hu : u = a := Subtype.ext (Subtype.ext (congrArg (Subtype.val ∘ Prod.fst) eq))
    have hv : v = b := Subtype.ext (Subtype.ext (congrArg (Subtype.val ∘ Prod.snd) eq))
    rw [hu, hv]
  · intro z
    obtain ⟨⟨u, v⟩, h⟩ := (bijective_skewAdjoint_decomposition (A := Matrix n n ℂ)).2 z.val
    change u.val + I • v.val = z.val at h
    have tr (w : skewAdjoint (Matrix n n ℂ)) : trace w.val ∈ skewAdjoint ℂ := by
      change star (trace w.val) = -trace w.val
      rw [← trace_conjTranspose]
      have hw : w.val.conjTranspose = -w.val := w.property
      rw [hw, trace_neg]
    have hz : trace z.val = 0 := z.property
    have eq := (bijective_skewAdjoint_decomposition (A := ℂ)).1
      (a₁ := (⟨_, tr u⟩, ⟨_, tr v⟩)) (a₂ := (0, 0)) (by
        change trace u.val + I • trace v.val = (0 : ℂ) + I • 0
        rw [← trace_smul, ← trace_add, h, hz, smul_zero, add_zero])
    let a : specialUnitaryLie n := ⟨⟨u.val, congrArg (Subtype.val ∘ Prod.fst) eq⟩, u.property⟩
    let b : specialUnitaryLie n := ⟨⟨v.val, congrArg (Subtype.val ∘ Prod.snd) eq⟩, v.property⟩
    exact ⟨1 ⊗ₜ[ℝ] a + I ⊗ₜ[ℝ] b, (calcF a b).trans (Subtype.ext h)⟩

end CatLib.LieTheory
