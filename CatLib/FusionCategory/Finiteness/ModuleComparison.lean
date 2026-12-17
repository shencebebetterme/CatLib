/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:09:10 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.ModuleConjugation

/-! # Recovering a module equivalence from conjugate actions

A monoidal isomorphism `E ∘ L_M(X) ∘ E⁻¹ ≅ L_N(X)` gives the
lineator `X ⊙ E⁻¹(n) ≅ E⁻¹(X ⊙ n)` by adjunction. Its two coherence
identities are exactly compatibility with the tensorator and the unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.LinearAction
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped MonoidalLeftAction
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {C M N : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Category* N]

section
variable [MonoidalCategory N] {F G : C ⥤ N} [F.Monoidal] [G.Monoidal]
    (a : F ⟶ G) [a.IsMonoidal]

private theorem tensor_oplax (X Y : C) :
    a.app (X ⊗ Y) ≫ δ G X Y = δ F X Y ≫ (a.app X ⊗ₘ a.app Y) := by
  apply (cancel_epi (μ F X Y)).mp
  rw [← Category.assoc, NatTrans.IsMonoidal.tensor, Category.assoc, μ_δ, Category.comp_id, μ_δ_assoc]

private theorem unit_oplax : a.app (𝟙_ C) ≫ η G = η F := by
  apply (cancel_epi (ε F)).mp
  rw [← Category.assoc, NatTrans.IsMonoidal.unit, ε_η, ε_η]

end

variable [MonoidalLeftAction C M] [MonoidalLeftAction C N] (E : M ≌ N)
  (e : curriedActionMop C M ⋙ conjugate E ≅ curriedActionMop C N) [e.hom.IsMonoidal]

/-- The mate of the action comparison under `E ⊣ E⁻¹`. -/
def comparisonMap (X : C) (n : N) :
    X ⊙ₗ E.inverse.obj n ⟶ E.inverse.obj (X ⊙ₗ n) :=
  E.toAdjunction.homEquiv _ _ ((e.hom.app X).unmop.app n)

instance (X : C) (n : N) : IsIso (comparisonMap E e X n) := by
  unfold comparisonMap
  rw [Adjunction.homEquiv_unit]
  change IsIso (E.unitIso.hom.app _ ≫ E.inverse.map (((e.app X).unmop.app n).hom))
  infer_instance

/-- The mate is coherent because `e` respects the unit and tensor maps. -/
@[instance_reducible] def comparisonLax : E.inverse.LaxLeftLinear C where
  μₗ := comparisonMap E e
  μₗ_naturality_left {X Y} f n := by
    apply E.toAdjunction.homEquiv_naturality_left_square
    exact congrArg (fun t => t.unmop.app n) (e.hom.naturality f)
  μₗ_naturality_right X {m n} f := by
    apply E.toAdjunction.homEquiv_naturality_left_square
    exact (e.hom.app X).unmop.naturality f
  μₗ_associativity X Y n := by
    rw [← Category.assoc]
    symm
    apply E.toAdjunction.homEquiv_naturality_left_square
    have h := tensor_oplax e.hom X Y
    rw [tensorHom_def'] at h
    have w := congrArg (fun t => t.unmop.app n) h
    change (e.hom.app (X ⊗ Y)).unmop.app n ≫ (αₗ X Y n).hom =
      (E.functor.map (αₗ X Y (E.inverse.obj n)).hom ≫
        E.functor.map (X ⊴ₗ E.unitIso.hom.app (Y ⊙ₗ E.inverse.obj n))) ≫
      E.functor.map (X ⊴ₗ E.inverse.map ((e.hom.app Y).unmop.app n)) ≫
        (e.hom.app X).unmop.app (Y ⊙ₗ n) at w
    unfold comparisonMap
    rw [Adjunction.homEquiv_unit]
    change E.functor.map ((αₗ X Y (E.inverse.obj n)).hom ≫
      X ⊴ₗ (E.unitIso.hom.app _ ≫ E.inverse.map _)) ≫ _ = _
    simp only [actionHomRight_comp, Functor.map_comp, Category.assoc] at w ⊢
    exact w.symm
  μₗ_unitality n := by
    have w := congrArg (fun t => t.unmop.app n) (unit_oplax e.hom)
    change (e.hom.app (𝟙_ C)).unmop.app n ≫ (λₗ[C] n).hom =
      E.functor.map (λₗ[C] (E.inverse.obj n)).hom ≫ E.counitIso.hom.app n at w
    unfold comparisonMap
    rw [← E.toAdjunction.homEquiv_naturality_right, w]
    exact (E.toAdjunction.homEquiv _ _).apply_symm_apply _ |>.symm

/-- A monoidal isomorphism of conjugated actions promotes `E⁻¹` to a
module equivalence `N ≃_C M`. -/
def ofComparison : ModuleEquivalence C N M := by
  letI := comparisonLax E e
  letI (X : C) (n : N) : IsIso (Functor.LaxLeftLinear.μₗ E.inverse X n) :=
    inferInstanceAs (IsIso (comparisonMap E e X n))
  exact { toFunctor := E.inverse, linear := ModuleInternalHom.leftLinearOfIsIso (C := C) _ }

end CatLib.LinearAction

namespace CatLib.LinearAction
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open scoped MonoidalLeftAction
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C M N P : Type*} [Category* C] [MonoidalCategory C]
  [Category* M] [Category* N] [Category* P] [MonoidalLeftAction C M] [MonoidalLeftAction C N]

/-- If two actions become monoidally isomorphic on a common category `P`,
then the original module categories are equivalent. -/
def moduleEquivalenceOfIso (E : M ≌ P) (F : N ≌ P)
    (e : curriedActionMop C M ⋙ conjugate E ≅ curriedActionMop C N ⋙ conjugate F)
    [he : e.hom.IsMonoidal] : ModuleEquivalence C M N := by
  let T := curriedActionMop C N ⋙ conjugate F
  letI := actionOfMonoidalFunctorToEndofunctorMop T
  let a : curriedActionMop C M ⋙ conjugate E ≅ curriedActionMop C P := e
  let b : curriedActionMop C N ⋙ conjugate F ≅ curriedActionMop C P := Iso.refl T
  letI : a.hom.IsMonoidal := he
  letI : b.hom.IsMonoidal := inferInstanceAs (NatTrans.IsMonoidal (𝟙 T))
  let U := (ofComparison E a).inverse
  let V := ofComparison F b
  exact { toModuleFunctor := U.toModuleFunctor.comp V.toModuleFunctor
          isEquivalence := inferInstanceAs (U.toFunctor ⋙ V.toFunctor).IsEquivalence }

end CatLib.LinearAction
