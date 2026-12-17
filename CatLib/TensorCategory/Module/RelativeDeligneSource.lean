/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:16:12 +08:00
-/
module

public import CatLib.TensorCategory.Module.BalancedInputEquivalence

/-! # Changing both inputs of the relative Deligne product

Linear module equivalences `M' ≃ M` and `N' ≃ N` give the exterior
pairing `(m,n) ↦ Fm ⊠ Gn`. They preserve the universal property in every
linear abelian target, including the category of balanced transformations.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
open Functor.LaxLeftLinear Functor.LeftLinear Functor.OplaxRightLinear Functor.RightLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {D M N M' N' P : Type*} [Category* D] [MonoidalCategory D]
    [Category* M] [Category* N] [Category* M'] [Category* N'] [Category* P]
    [MonoidalRightAction D M] [MonoidalLeftAction D N]
    [MonoidalRightAction D M'] [MonoidalLeftAction D N']
open MonoidalOpposite Functor.OplaxLeftLinear
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
attribute [local instance] ModuleFunctor.toRightLinear

open Limits
universe v u
variable (k : Type*) [Field k] [Abelian M] [Abelian N] [Abelian M'] [Abelian N'] [Abelian P]
    [Linear k M] [Linear k N] [Linear k M'] [Linear k N'] [Linear k P]

namespace BalancedBifunctor

/-- Separately right-exact linear functors stay so under right-exact
linear changes of the inputs. -/
def restrictInputs (F : ModuleFunctor Dᴹᵒᵖ M' M) (G : ModuleFunctor D N' N)
    (hF : rightExactLinear k M' M F.toFunctor) (hG : rightExactLinear k N' N G.toFunctor) :
    RightExactBalancedFunctor D M N P k ⥤ RightExactBalancedFunctor D M' N' P k :=
  (rightExactBalanced D M' N' P k).lift
    ((rightExactBalanced D M N P k).ι ⋙ precomposition (D := D) F.toFunctor G.toFunctor) (by
      intro B
      constructor
      · intro n
        change rightExactLinear k M' P ((B.obj.precompose F.toFunctor G.toFunctor).first n)
        rw [precompose_first]
        exact rightExactLinear_comp k P hF (B.property.1 (G.toFunctor.obj n))
      · intro m
        change rightExactLinear k N' P ((B.obj.precompose F.toFunctor G.toFunctor).second m)
        rw [precompose_second]
        exact rightExactLinear_comp k P hG (B.property.2 (F.toFunctor.obj m)))

variable (F : ModuleEquivalence Dᴹᵒᵖ M' M) (G : ModuleEquivalence D N' N)
    [F.toFunctor.Linear k] [G.toFunctor.Linear k]

/-- The equivalence of input categories restricts to the right-exact
linear subcategories. -/
def exactInputEquivalence :
    RightExactBalancedFunctor D M N P k ≌ RightExactBalancedFunctor D M' N' P k := by
  let R := restrictInputs (P := P) k F.toModuleFunctor G.toModuleFunctor
    ⟨inferInstanceAs (PreservesFiniteColimits F.toFunctor), inferInstance⟩
    ⟨inferInstanceAs (PreservesFiniteColimits G.toFunctor), inferInstance⟩
  let : F.toFunctor.asEquivalence.functor.Linear k := inferInstanceAs (F.toFunctor.Linear k)
  let : G.toFunctor.asEquivalence.functor.Linear k := inferInstanceAs (G.toFunctor.Linear k)
  let S := restrictInputs (P := P) k F.inverse.toModuleFunctor G.inverse.toModuleFunctor
    ⟨inferInstanceAs (PreservesFiniteColimits F.toFunctor.asEquivalence.inverse),
      inferInstanceAs (F.toFunctor.asEquivalence.inverse.Linear k)⟩
    ⟨inferInstanceAs (PreservesFiniteColimits G.toFunctor.asEquivalence.inverse),
      inferInstanceAs (G.toFunctor.asEquivalence.inverse.Linear k)⟩
  let e := inputEquivalence (P := P) F G
  exact CategoryTheory.Equivalence.mk R S
    (NatIso.ofComponents (fun B => ObjectProperty.isoMk _ (e.unitIso.app B.obj))
      (fun a => ObjectProperty.hom_ext _ (e.unitIso.hom.naturality a.hom)))
    (NatIso.ofComponents (fun B => ObjectProperty.isoMk _ (e.counitIso.app B.obj))
      (fun a => ObjectProperty.hom_ext _ (e.counitIso.hom.naturality a.hom)))

end BalancedBifunctor

open BalancedBifunctor
variable {k} (T : RelativeDeligneTensorProduct.{v,u} (C := D) (M := M) (N := N) (P := P) k)
    (F : ModuleEquivalence Dᴹᵒᵖ M' M) (G : ModuleEquivalence D N' N)
    [F.toFunctor.Linear k] [G.toFunctor.Linear k]

/-- The relative Deligne universal property is invariant under changes of
both module presentations. -/
def RelativeDeligneTensorProduct.ofSourceEquivalence :
    RelativeDeligneTensorProduct.{v,u} (C := D) (M := M') (N := N') (P := P) k where
  tensor := (exactInputEquivalence k F G).functor.obj T.tensor
  universal X _ _ _ := by
    let R := relativeDeligneRestriction X k T.tensor
    let S := (exactInputEquivalence (P := X) k F G).functor
    let : R.IsEquivalence := T.universal X
    let : S.IsEquivalence := (exactInputEquivalence k F G).isEquivalence_functor
    apply Functor.isEquivalence_of_iso (F := R ⋙ S)
    refine NatIso.ofComponents (fun J => ?_) ?_
    · apply ObjectProperty.isoMk
      exact BalancedBifunctor.isoMk (B := ((R ⋙ S).obj J).obj) (D := _) (Iso.refl _) (by
        intro m d n
        change ((T.tensor.obj.postcompose J.obj).pullBalance F.toFunctor G.toFunctor m d n).hom ≫
            𝟙 _ = 𝟙 _ ≫ J.obj.map (T.tensor.obj.pullBalance F.toFunctor G.toFunctor m d n).hom
        erw [Category.comp_id, Category.id_comp, pullBalance_hom, pullBalance_hom, postcompose_contract])
    · intro J K a
      apply ObjectProperty.hom_ext
      apply BalancedBifunctor.Hom.ext
      ext p
      change a.hom.app _ ≫ 𝟙 _ = 𝟙 _ ≫ a.hom.app _
      simp

end CatLib
