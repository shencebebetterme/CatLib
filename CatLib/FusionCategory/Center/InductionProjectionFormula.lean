/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.Center.Induction
public import CatLib.FusionCategory.Center.Rigid
public import Mathlib.CategoryTheory.Adjunction.Unique

/-! # Projection formula for central induction -/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory CategoryTheory.MonoidalCategory CatLib CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
attribute [local instance] centerRigid

/-- The right adjoint of central forgetting is a module functor for the
left action of the center. -/
def centralRightAdjoint_projection {I : C ⥤ Center C} (h : Center.forget C ⊣ I) (Z : Center C) :
    tensorLeft Z.1 ⋙ I ≅ I ⋙ tensorLeft Z := by
  let F := Center.forget C
  let U := (Zᘁ : Center C)
  let hC := tensorLeftAdjunction Z.1 (Z.1ᘁ)
  let hZ := tensorLeftAdjunction Z U
  let commuting : F ⋙ tensorLeft (Z.1ᘁ) ≅ tensorLeft U ⋙ F :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by simp [F, U]; rfl)
  exact (h.comp hC).rightAdjointUniq (hZ.comp h |>.ofNatIsoLeft commuting.symm)

/-- Tensoring a central induction by a central object corresponds to
tensoring the inducing object by its underlying object. -/
def centralInduction_projection (k : Type*) [Field k] [IsAlgClosed k] [Abelian C] [Linear k C]
    [MonoidalPreadditive C] [IsFusionCategory k C] [Fintype (SimpleClass C)] (Z : Center C) (V : C) :
    centralInductionObj k (Z.1 ⊗ V) ≅ Z ⊗ centralInductionObj k V :=
  (centralRightAdjoint_projection (inductionAdjunction (C := C) k).2 Z).app V

end CatLib
