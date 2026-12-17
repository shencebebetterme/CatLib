/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:11:23 +08:00
-/
module

public import CatLib.TensorCategory.Module.BlockMoritaEvaluation

/-!
# The unit comparison for translation in a diagonal block

Translation by the supporting summand U is the identity on its column,
via the support isomorphism. The comparison is a module transformation
by the associator's naturality and the right unitor tensor identity.
-/

@[expose] public section
noncomputable section
namespace CatLib.BlockMorita

open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped CatLib.SerreSubcategory MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]
    {U : C} (u : Retract U (𝟙_ C))

local notation "R" => RightExactModuleFunctor C (Column u) (Column u) k

/-- The tensor unit in the diagonal block, with both support conditions. -/
def blockUnit : Block u u := ⟨U, unit_row k u, (columnUnit k u).property⟩

/-- Right translation by the unit summand is naturally the identity module functor. -/
def translationUnitIso : 𝟙_ R ≅ translate k u u (blockUnit k u) := by
  let T := (translate k u u (blockUnit k u)).obj
  let I := (𝟙_ R).obj
  let e : T.toFunctor ≅ I.toFunctor := NatIso.ofComponents
    (fun m => (column u).isoMk (columnIso u m)) (by
      intro m n f
      apply (column u).hom_ext
      exact (projectCounit k u).naturality f.hom)
  have h : IsModuleNatTrans C (F := T.toFunctor) (G := I.toFunctor) e.hom := by
    intro X m
    apply (column u).hom_ext
    change ((α_ X m.obj U).inv ≫ 𝟙 (X ⊗ m.obj) ▷ U) ≫ (X ⊗ m.obj) ◁ u.i ≫ (ρ_ (X ⊗ m.obj)).hom =
      X ◁ (m.obj ◁ u.i ≫ (ρ_ m.obj).hom) ≫ 𝟙 _
    rw [id_whiskerRight, Category.comp_id, Category.comp_id, ← associator_inv_naturality_right_assoc,
      rightUnitor_tensor_hom, Iso.inv_hom_id_assoc, whiskerLeft_comp]
  exact ObjectProperty.isoMk _ (ModuleFunctor.isoMk e h (h.inv e)).symm

@[simp] theorem translationUnitIso_hom_app (m : Column u) :
    ((translationUnitIso k u).hom.hom.hom.app m).hom = (columnIso u m).inv := rfl

@[simp] theorem translationUnitIso_inv_app (m : Column u) :
    ((translationUnitIso k u).inv.hom.hom.app m).hom = (columnIso u m).hom := rfl

end CatLib.BlockMorita
