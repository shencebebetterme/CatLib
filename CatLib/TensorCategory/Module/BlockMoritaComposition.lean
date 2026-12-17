/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:10:58 +08:00
-/
module

public import CatLib.TensorCategory.Module.BlockMoritaEvaluation

/-! # Composition of right translations between columns (EGNO 7.17.5)

Under the block equivalence, the comparison between composition and the
ambient tensor product is the associator evaluated in the source column.
-/

@[expose] public section
noncomputable section
namespace CatLib.BlockMorita

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open RightExactModuleFunctor
open scoped CatLib.SerreSubcategory MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]
    {U V W : C} (u : Retract U (𝟙_ C)) (v : Retract V (𝟙_ C)) (w : Retract W (𝟙_ C))

/-- For consecutive blocks the ambient associator intertwines the actions
on the two translations. -/
def translationComposition (X : Block u v) (Y : Block v w)
    (h : block u w (X.obj ⊗ Y.obj)) :
    (precompose (Column w) (translate k u v X)).obj (translate k v w Y) ≅
      translate k u w ⟨X.obj ⊗ Y.obj, h⟩ := by
  let L := (translate k u v X).obj.comp (translate k v w Y).obj
  let R := (translate k u w ⟨X.obj ⊗ Y.obj, h⟩).obj
  let e : L.toFunctor ≅ R.toFunctor := NatIso.ofComponents
    (fun m => (column w).isoMk (α_ m.obj X.obj Y.obj)) (by
      intro m n f
      apply (column w).hom_ext
      exact associator_naturality_left f.hom X.obj Y.obj)
  have eq : IsModuleNatTrans C (F := L.toFunctor) (G := R.toFunctor) e.hom := by
    intro A m
    apply (column w).hom_ext
    change (((α_ A (m.obj ⊗ X.obj) Y.obj).inv ≫ 𝟙 _ ▷ Y.obj) ≫
        ((α_ A m.obj X.obj).inv ≫ 𝟙 _ ▷ X.obj) ▷ Y.obj) ≫
          (α_ (A ⊗ m.obj) X.obj Y.obj).hom =
        A ◁ (α_ m.obj X.obj Y.obj).hom ≫ (α_ A m.obj (X.obj ⊗ Y.obj)).inv ≫
          𝟙 _ ▷ (X.obj ⊗ Y.obj)
    simp only [id_whiskerRight, Category.comp_id]
    monoidal
  exact ObjectProperty.isoMk _ (ModuleFunctor.isoMk (F := L) (G := R) e eq (eq.inv e))

end CatLib.BlockMorita
