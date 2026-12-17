/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.SimpleTrace
public import CatLib.TensorCategory.Sphericalization.SphericalLifts

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
open CatLib

namespace CatLib

set_option backward.isDefEq.respectTransparency false

export CatLib.FusionCenter
  (simple_leftQuantumTrace_ne_zero)

/-- Reversing the sign of a normalized lift negates its quantum dimension. -/
theorem normalizedLift_opposite_trace {D : Type*} [Category* D] [Abelian D] [Linear ℂ D]
    [MonoidalCategory D] [RigidCategory D] [MonoidalPreadditive D] [IsFusionCategory ℂ D]
    {X : D} {δ : X ≅ (doubleDual D).obj ((doubleDual D).obj X)} (s : NormalizedLift X δ) :
    leftQuantumTrace s.opposite.1.hom = -leftQuantumTrace s.1.hom := by
  apply End.ext
  change η_ X (Xᘁ) ≫ ((-1 : ℂ) • s.1.hom) ▷ (Xᘁ : D) ≫ ε_ (Xᘁ : D) ((Xᘁ : D)ᘁ) = _
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, neg_one_smul]
  rfl

end CatLib
