/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:17:34 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.VertexTransport
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.Algebra.Module.Submodule.Equiv

/-! # Trivalent vertices under fully faithful tensor functors

The vertex transport is a linear equivalence. When the unit is identified
by the unit constraint, the two canonical unit vertices are fixed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Recoupling
open CategoryTheory MonoidalCategory Functor.Monoidal Functor.OplaxMonoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] {X Y W : C} {X' Y' W' : D}

theorem mapVertex_left (i : F.obj X ≅ X') :
    mapVertex F (εIso F).symm i i (λ_ X).inv = (λ_ X').inv := by
  change i.inv ≫ F.map (λ_ X).inv ≫ δ F _ _ ≫ (η F ⊗ₘ i.hom) = _
  rw [δ_comp_η_tensorHom,← leftUnitor_inv_naturality,← Category.assoc (F.map _),
    ← F.map_comp,Iso.inv_hom_id,F.map_id,Category.id_comp,Iso.inv_hom_id_assoc]

theorem mapVertex_right (i : F.obj X ≅ X') :
    mapVertex F i (εIso F).symm i (ρ_ X).inv = (ρ_ X').inv := by
  change i.inv ≫ F.map (ρ_ X).inv ≫ δ F _ _ ≫ (i.hom ⊗ₘ η F) = _
  rw [δ_comp_tensorHom_η,← rightUnitor_inv_naturality,← Category.assoc (F.map _),
    ← F.map_comp,Iso.inv_hom_id,F.map_id,Category.id_comp,Iso.inv_hom_id_assoc]

variable (k : Type*) [Semiring k] [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
    [F.Full] [F.Faithful] [F.Additive] [F.Linear k]
    (iX : F.obj X ≅ X') (iY : F.obj Y ≅ Y') (iW : F.obj W ≅ W')

/-- The induced isomorphism on a multiplicity space. -/
def vertexEquiv : (W ⟶ X ⊗ Y) ≃ₗ[k] (W' ⟶ X' ⊗ Y') :=
  (LinearEquiv.ofBijective (F.mapLinearMap k) ⟨F.map_injective,F.map_surjective⟩).trans
    (Linear.homCongr k iW ((μIso F X Y).symm ≪≫ tensorIso iX iY))

theorem vertexEquiv_apply (v : W ⟶ X ⊗ Y) :
    vertexEquiv F k iX iY iW v = mapVertex F iX iY iW v := by
  rw [vertexEquiv,LinearEquiv.trans_apply,Linear.homCongr_apply,Category.assoc]
  rfl

end CatLib.Recoupling
