/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:15:13 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimoduleCategoryEquivalence
public import CatLib.CategoryTheory.Monoidal.InvertibleClasses

/-!
# The monoidal category of bimodule endofunctors

The product is diagrammatic composition, `(F ⊗ G)(m) = G(F(m))`.
Consequently its invertible objects are exactly bimodule autoequivalences.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleFunctor
open CategoryTheory MonoidalCategory MonoidalOpposite
set_option backward.isDefEq.respectTransparency false
variable {C D M N : Type*} [Category* C] [Category* D] [Category* M] [Category* N]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M] [MonoidalLeftAction C N]
  [MonoidalRightAction D M] [MonoidalRightAction D N] [BimoduleCategory C D M] [BimoduleCategory C D N]

instance : (forget (C := C) (D := D) (M := M) (N := N)).Faithful where
  map_injective := Hom.ext

instance : MonoidalCategoryStruct (BimoduleFunctor C D M M) where
  tensorObj := comp
  whiskerLeft X _ _ f := whiskerLeft X f
  whiskerRight f Y := whiskerRight f Y
  tensorUnit := id C D M
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor

attribute [local instance] endofunctorMonoidalCategory

/-- Forgetting the actions commutes with composition, so monoidal coherence follows
by faithfulness from the monoidal category of endofunctors. -/
instance : MonoidalCategory (BimoduleFunctor C D M M) :=
  Monoidal.induced (forget (C := C) (D := D) (M := M) (N := M))
    { μIso _ _ := Iso.refl _
      εIso := Iso.refl _
      whiskerLeft_eq := by intro X Y Z f; ext m; change f.hom.app _ = 𝟙 _ ≫ f.hom.app _ ≫ 𝟙 _; simp
      whiskerRight_eq := by intro X Y f Z; ext m; change Z.toFunctor.map (f.hom.app m) = 𝟙 _ ≫ Z.toFunctor.map (f.hom.app m) ≫ 𝟙 _; simp
      tensorHom_eq := by
        intro F G H K f g
        ext m
        change H.toFunctor.map (f.hom.app m) ≫ g.hom.app _ = 𝟙 _ ≫ (f.hom ◫ g.hom).app m ≫ 𝟙 _
        simp
      associator_eq := by
        intro X Y Z
        simp [MonoidalCategory.tensorIso]
        ext m
        change 𝟙 (Z.toFunctor.obj (Y.toFunctor.obj (X.toFunctor.obj m))) =
          𝟙 _ ≫ Z.toFunctor.map (𝟙 _) ≫ 𝟙 _
        simp
      leftUnitor_eq := by
        intro X
        simp [MonoidalCategory.tensorIso]
        ext m
        change 𝟙 _ = 𝟙 _ ≫ X.toFunctor.map (𝟙 _) ≫ 𝟙 _
        simp
      rightUnitor_eq := by
        intro X
        simp [MonoidalCategory.tensorIso]
        ext m
        change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
        simp }

/-- Two-sided invertibility under composition is precisely the existence
of a bimodule equivalence with this forward functor. -/
theorem invertible_iff_equivalence (T : BimoduleFunctor C D M M) :
    IsTensorInvertible T ↔ ∃ e : BimoduleCategoryEquivalence C D M M, e.functor = T := by
  constructor
  · rintro ⟨S,⟨u⟩,⟨v⟩⟩
    exact ⟨⟨T, S, u.symm, v⟩, rfl⟩
  · rintro ⟨e,rfl⟩
    exact ⟨e.inverse, ⟨e.unitIso.symm⟩, ⟨e.counitIso⟩⟩

end CatLib.BimoduleFunctor
