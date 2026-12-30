/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:26:30 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.ExtensionEquivalence

/-! # Diagrams of algebras over a commutative algebra

An algebra diagram equipped with a natural map from a fixed algebra
induces a diagram of relative algebras in its local module category.
The construction uses the original objects and arrows as carriers.
-/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {C J : Type*} [Category* C] [Category* J] [MonoidalCategory C] [BraidedCategory C]
    {A : C} [MonObj A] (B : J ⥤ Mon C) (u : (Functor.const J).obj (Mon.mk A) ⟶ B)

omit [BraidedCategory C] in
/-- Naturality of the extension maps on the underlying arrows. -/
theorem relativeDiagram_w {i j : J} (p : i ⟶ j) :
    (u.app i).hom ≫ (B.map p).hom = (u.app j).hom := by
  exact congrArg Mon.Hom.hom ((u.naturality p).symm.trans (Category.id_comp _))

variable [IsCommMonObj A] [∀ i, IsCommMonObj (B.obj i).X] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

/-- The diagram obtained by viewing each algebra as an algebra of local modules. -/
def relativeDiagram : J ⥤ Mon (LocalModules A) where
  obj i := (fromExtension (A := A) (u.app i).hom).toMon
  map {i j} p := (fromExtensionMap (A := A) (u.app i).hom (u.app j).hom
    (B.map p).hom (relativeDiagram_w B u p)).hom
  map_id i := by
    apply Mon.Hom.ext
    apply (forget A).map_injective
    rw [forget_fromExtensionMap, B.map_id]
    rfl
  map_comp p q := by
    apply Mon.Hom.ext
    apply (forget A).map_injective
    rw [Mon.comp_hom', (forget A).map_comp, forget_fromExtensionMap, forget_fromExtensionMap,
      forget_fromExtensionMap, B.map_comp]
    rfl

@[simp] theorem relativeDiagram_map {i j : J} (p : i ⟶ j) :
    (forget A).map ((relativeDiagram B u).map p).hom = (B.map p).hom :=
  forget_fromExtensionMap (A := A) _ _ _ (relativeDiagram_w B u p)

end CatLib.LocalModules
