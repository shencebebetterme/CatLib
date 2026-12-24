/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:26:15 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.Cover.Universal

/-! # Checking a pivot after a faithful tensor functor

A family of isomorphisms to the double dual inherits the tensor law from
its image. A pivotal functor transports both traces by its unit comparison.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.PivotalPair
open CategoryTheory MonoidalCategory Frobenius.PivotalTransport
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] RightRigidCategory.rightDual
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] [RightRigidCategory C] [RightRigidCategory D]
    {F : C ⥤ D} [F.Monoidal] {p : PivotalStructure C} {q : PivotalStructure D}

/-- Tensor compatibility can be tested after a faithful functor. -/
theorem tensor_of_faithful (F : C ⥤ D) [F.Monoidal] [F.Faithful]
    (u : ∀ X : C, X ≅ (doubleDual C).obj X) (q : PivotalStructure D)
    (h : ∀ X, F.map (u X).hom ≫ (doubleComparison F X).hom = q.iso.hom.app (F.obj X))
    (X Y : C) : (u (X ⊗ Y)).hom = ((u X).hom ⊗ₘ (u Y).hom) ≫ (doubleDualTensor X Y).hom := by
  apply F.map_injective
  apply (cancel_mono (doubleComparison F (X ⊗ Y)).hom).mp
  apply (cancel_epi (μ F X Y)).mp
  rw [h]
  refine Eq.trans (q.iso.hom.naturality (μ F X Y)) ?_
  refine Eq.trans ?_ (image_tensor F ⟨X,u X⟩ ⟨Y,u Y⟩).symm
  rw [q.tensor, ← h X, ← h Y]
  rfl

variable (h : Preserves F p q) {X : C}
include h

/-- The unit comparison transports the left trace. -/
theorem Preserves.leftTrace (f : X ⟶ X) :
    q.leftTrace (F.map f) = ε F ≫ F.map (p.leftTrace f) ≫ η F := by
  let P := Pairings.ofLift (p.iso.app X)
  have e : (push F P).liftIso.hom = q.iso.hom.app (F.obj X) := (push_ofLift F _).trans (h X)
  rw [PivotalStructure.leftTrace_pairings (push F P) (Iso.ext e.symm),
    PivotalStructure.leftTrace_pairings P (Pairings.liftIso_ofLift _).symm]
  change (ε F ≫ F.map P.forward.coevaluation' ≫ δ F X P.dual) ≫
    F.map f ▷ F.obj P.dual ≫ μ F X P.dual ≫ F.map P.backward.evaluation' ≫ η F = _
  simp only [Category.assoc, δ_natural_left_assoc, δ_μ_assoc, F.map_comp]

/-- The same formula for the right trace. -/
theorem Preserves.rightTrace (f : X ⟶ X) :
    q.rightTrace (F.map f) = ε F ≫ F.map (p.rightTrace f) ≫ η F := by
  let P := Pairings.ofLift (p.iso.app X)
  have e : (push F P).liftIso.hom = q.iso.hom.app (F.obj X) := (push_ofLift F _).trans (h X)
  rw [PivotalStructure.rightTrace_pairings (push F P) (Iso.ext e.symm),
    PivotalStructure.rightTrace_pairings P (Pairings.liftIso_ofLift _).symm]
  change (ε F ≫ F.map P.backward.coevaluation' ≫ δ F P.dual X) ≫
    F.obj P.dual ◁ F.map f ≫ μ F P.dual X ≫ F.map P.forward.evaluation' ≫ η F = _
  simp only [Category.assoc, δ_natural_right_assoc, δ_μ_assoc, F.map_comp]

end CatLib.FusionCenter.PivotalPair
