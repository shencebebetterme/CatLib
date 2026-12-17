/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 05:46:26 +08:00
-/
module

public import CatLib.TensorCategory.Module.BalancedRestriction

/-! # Changing the right module presentation of a relative Deligne product

A linear module equivalence `F : M ≃ M'` identifies `M ⊠_C N` with `M' ⊠_C N`.
The exterior bifunctor is `(m,n) ↦ F(m) ⊠ n`, including its induced balancing.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite Limits
open scoped MonoidalRightAction MonoidalLeftAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
universe v u
variable {C M M' N E : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Category* M']
  [Category* N] [Category* E] [MonoidalRightAction C M] [MonoidalRightAction C M'] [MonoidalLeftAction C N]
  (k : Type*) [Field k] [Abelian M] [Abelian M'] [Abelian N] [Abelian E]
  [Linear k M] [Linear k M'] [Linear k N] [Linear k E]

namespace BalancedBifunctor
variable (F : ModuleFunctor Cᴹᵒᵖ M M') (hF : rightExactLinear k M M' F.toFunctor)

include hF in
/-- In the first variable the restricted slice is `F ⋙ B(−,n)`; the second
slice is naturally isomorphic to `B(Fm,−)`. -/
theorem pullRight_rightExact (B : RightExactBalancedFunctor C M' N E k) :
    rightExactBalanced C M N E k (pullRight F B.obj) := by
  constructor
  · intro n
    exact rightExactLinear_comp k E (F := F.toFunctor) (G := Prod.sectL M' n ⋙ B.obj.toFunctor)
      hF (B.property.1 n)
  · intro m
    let K := Prod.sectR (F.toFunctor.obj m) N ⋙ B.obj.toFunctor
    let i : K ≅ Prod.sectR m N ⋙ (pullRight F B.obj).toFunctor :=
      NatIso.ofComponents (fun _ => Iso.refl _) (by
        intro n n' f
        change B.obj.toFunctor.map (𝟙 _ ×ₘ f) ≫ 𝟙 _ = 𝟙 _ ≫ B.obj.toFunctor.map (F.toFunctor.map (𝟙 _) ×ₘ f)
        simp)
    let : PreservesFiniteColimits K := (B.property.2 (F.toFunctor.obj m)).1
    let : K.Linear k := (B.property.2 (F.toFunctor.obj m)).2
    exact ⟨preservesFiniteColimits_of_natIso i, Functor.linear_of_iso k i⟩

/-- Restrict a right-exact balanced functor by a right-exact linear module functor. -/
def restrictRightExact : RightExactBalancedFunctor C M' N E k ⥤ RightExactBalancedFunctor C M N E k :=
  (rightExactBalanced C M N E k).lift ((rightExactBalanced C M' N E k).ι ⋙ restrictionRight F)
    (pullRight_rightExact k F hF)

/-- The equivalence on balanced functors restricts to the right-exact linear ones. -/
def rightExactEquivalence (K : ModuleEquivalence Cᴹᵒᵖ M M') [K.toFunctor.Linear k] :
    RightExactBalancedFunctor C M' N E k ≌ RightExactBalancedFunctor C M N E k := by
  let R := restrictRightExact (N := N) (E := E) k K.toModuleFunctor
    ⟨inferInstanceAs (PreservesFiniteColimits K.toFunctor), inferInstance⟩
  let : K.toFunctor.asEquivalence.functor.Linear k := inferInstanceAs (K.toFunctor.Linear k)
  let S := restrictRightExact (N := N) (E := E) k K.inverse.toModuleFunctor
    ⟨inferInstanceAs (PreservesFiniteColimits K.toFunctor.asEquivalence.inverse),
      inferInstanceAs (K.toFunctor.asEquivalence.inverse.Linear k)⟩
  let e := restrictionEquivalence (N := N) (E := E) K
  exact CategoryTheory.Equivalence.mk R S
    (NatIso.ofComponents (fun B => ObjectProperty.isoMk _ (e.unitIso.app B.obj))
      (fun a => ObjectProperty.hom_ext _ (e.unitIso.hom.naturality a.hom)))
    (NatIso.ofComponents (fun B => ObjectProperty.isoMk _ (e.counitIso.app B.obj))
      (fun a => ObjectProperty.hom_ext _ (e.counitIso.hom.naturality a.hom)))

end BalancedBifunctor
namespace RelativeDeligneTensorProduct
variable {k} (T : RelativeDeligneTensorProduct.{v,u} (C := C) (M := M') (N := N) (P := E) k)
  (F : ModuleEquivalence Cᴹᵒᵖ M M') [F.toFunctor.Linear k]

/-- Pulling the exterior bifunctor back along a linear module equivalence
`M ≃ M'` realizes the relative Deligne product of `M` and `N`. -/
def ofRightEquivalence : RelativeDeligneTensorProduct.{v,u} (C := C) (M := M) (N := N) (P := E) k where
  tensor := (BalancedBifunctor.rightExactEquivalence k F).functor.obj T.tensor
  universal D _ _ _ := by
    let R := relativeDeligneRestriction D k T.tensor
    let S := (BalancedBifunctor.rightExactEquivalence (N := N) (E := D) k F).functor
    let : R.IsEquivalence := T.universal D
    let : S.IsEquivalence := (BalancedBifunctor.rightExactEquivalence k F).isEquivalence_functor
    apply Functor.isEquivalence_of_iso (F := R ⋙ S)
    refine NatIso.ofComponents (fun G => ?_) ?_
    · apply ObjectProperty.isoMk
      exact BalancedBifunctor.isoMk (B := ((R ⋙ S).obj G).obj) (D := _) (Iso.refl _) (by
        intro m x n
        change (_ ≫ _) ≫ 𝟙 _ = 𝟙 _ ≫ G.obj.map (_ ≫ _)
        simp
        rfl)
    · intro G H a
      apply ObjectProperty.hom_ext
      apply BalancedBifunctor.Hom.ext
      ext p
      change a.hom.app _ ≫ 𝟙 _ = 𝟙 _ ≫ a.hom.app _
      simp

end RelativeDeligneTensorProduct
end CatLib
