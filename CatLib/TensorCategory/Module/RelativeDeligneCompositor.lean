/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:25:29 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeDeligneFunctor
public import CatLib.TensorCategory.Module.MoritaCoherence
public import CatLib.TensorCategory.Module.BalancedTripleLift

/-! # Composition on relative Deligne products

The comparison for a composite of module functors is determined on
exterior pairs. The two middle lineators compose in opposite orders.
The balanced universal property then extends the comparison to all
objects of the relative product.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeDeligneTensorProduct
open CategoryTheory MonoidalCategory MonoidalOpposite Limits
open Functor.LaxLeftLinear Functor.OplaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
universe v u
variable {k : Type*} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    {M N M' N' M'' N'' P Q R : Type u}
    [Category.{v} M] [Category.{v} N] [Category.{v} P]
    [Category.{v} M'] [Category.{v} N'] [Category.{v} Q]
    [Category.{v} M''] [Category.{v} N''] [Category.{v} R]
    [Abelian M] [Abelian N] [Abelian P] [Linear k M] [Linear k N] [Linear k P]
    [Abelian M'] [Abelian N'] [Abelian Q] [Linear k M'] [Linear k N'] [Linear k Q]
    [Abelian M''] [Abelian N''] [Abelian R] [Linear k M''] [Linear k N''] [Linear k R]
    [MonoidalRightAction C M] [MonoidalLeftAction C N]
    [MonoidalRightAction C M'] [MonoidalLeftAction C N']
    [MonoidalRightAction C M''] [MonoidalLeftAction C N'']
    (T : RelativeDeligneTensorProduct.{v,u} (C := C) (M := M) (N := N) (P := P) k)
    (S : RelativeDeligneTensorProduct.{v,u} (C := C) (M := M') (N := N') (P := Q) k)
    (U : RelativeDeligneTensorProduct.{v,u} (C := C) (M := M'') (N := N'') (P := R) k)

theorem isoOfRestriction_app (F G : RightExactLinearFunctor k P Q)
    (e : T.tensor.obj.postcompose F.obj ≅ T.tensor.obj.postcompose G.obj) (m : M) (n : N) :
    (T.isoOfRestriction F G e).hom.app (T.tensor.obj.toFunctor.obj (m,n)) =
      e.hom.hom.app (m,n) := by
  let H := relativeDeligneRestriction Q k T.tensor
  let := T.universal Q
  let i : H.obj F ≅ H.obj G := ObjectProperty.isoMk _ e
  exact congrArg (fun t : H.obj F ⟶ H.obj G => t.hom.hom.app (m,n))
    (H.asEquivalence.fullyFaithfulFunctor.map_preimage i.hom)

local notation "I₁" => (𝟙_ (RightExactModuleFunctor Cᴹᵒᵖ M M k))
local notation "I₂" => (𝟙_ (RightExactModuleFunctor C N N k))

def identityExterior :
    (T.mapExterior I₁ I₂).obj ≅ T.tensor.obj := by
  refine BalancedBifunctor.isoMk (Iso.refl _) ?_
  intro m x n
  rw [T.mapExterior_balance]
  change (_ ≫ _ ≫ T.tensor.obj.toFunctor.map (𝟙 _ ×ₘ 𝟙 _)) ≫ 𝟙 _ = 𝟙 _ ≫ _
  change (T.tensor.obj.toFunctor.map (𝟙 _) ≫ _ ≫ T.tensor.obj.toFunctor.map (𝟙 _)) ≫ 𝟙 _ = 𝟙 _ ≫ _
  rw [T.tensor.obj.toFunctor.map_id, T.tensor.obj.toFunctor.map_id, Category.id_comp,
    Category.comp_id, Category.id_comp, Category.comp_id]
  rfl

/-- The identity module functors induce the identity on the relative product. -/
def mapIdentity : (T.mapModuleFunctors T I₁ I₂).obj ≅ 𝟭 P :=
  T.isoOfRestriction _ ⟨𝟭 P, inferInstanceAs (PreservesFiniteColimits (𝟭 P)), inferInstance⟩
    (T.mapModuleFunctorsIso T I₁ I₂ ≪≫ T.identityExterior)

theorem mapIdentity_app (m : M) (n : N) :
    T.mapIdentity.hom.app (T.tensor.obj.toFunctor.obj (m,n)) =
      (T.mapModuleFunctorsApp T I₁ I₂ m n).hom := by
  rw [mapIdentity, isoOfRestriction_app]
  exact Category.comp_id (T.mapModuleFunctorsApp T I₁ I₂ m n).hom

variable (F : RightExactModuleFunctor Cᴹᵒᵖ M M' k) (G : RightExactModuleFunctor C N N' k)
    (H : RightExactModuleFunctor Cᴹᵒᵖ M' M'' k) (K : RightExactModuleFunctor C N' N'' k)
set_option quotPrecheck false
local notation "FH" => (RightExactModuleFunctor.postcompose M H).obj F
local notation "GK" => (RightExactModuleFunctor.postcompose N K).obj G
local notation "J" => (S.mapModuleFunctors U H K).obj

/-- Pull the second comparison back along the first pair of module functors. -/
def compositeExterior :
    (S.mapExterior F G).obj.postcompose J ≅ (U.mapExterior FH GK).obj := by
  refine BalancedBifunctor.isoMk
    (Functor.isoWhiskerLeft (F.obj.toFunctor.prod G.obj.toFunctor)
      (BalancedBifunctor.forget.mapIso (S.mapModuleFunctorsIso U H K))) ?_
  intro m x n
  let i := S.mapModuleFunctorsIso U H K
  let p := F.obj.toFunctor.obj m
  let q := G.obj.toFunctor.obj n
  let f := δₗ F.obj.toFunctor (mop x) m
  let g := μₗ G.obj.toFunctor x n
  have b := i.hom.comm p x q
  have a := i.hom.hom.naturality (f ×ₘ 𝟙 q)
  have c := i.hom.hom.naturality (𝟙 p ×ₘ g)
  change (J).map ((S.mapExterior F G).obj.balance m x n).hom ≫
    i.hom.hom.app (p,G.obj.toFunctor.obj (x ⊙ₗ n)) =
    i.hom.hom.app (F.obj.toFunctor.obj (m ⊙ᵣ x),q) ≫ _
  rw [S.mapExterior_balance, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  erw [c, ← Category.assoc _ _ ((U.mapExterior H K).obj.toFunctor.map _), b,
    Category.assoc, ← Category.assoc, a]
  rw [U.mapExterior_balance, U.mapExterior_balance]
  have l : (U.mapExterior H K).obj.toFunctor.map (f ×ₘ 𝟙 q) =
      U.tensor.obj.toFunctor.map (H.obj.toFunctor.map f ×ₘ K.obj.toFunctor.map (𝟙 q)) := rfl
  have r : (U.mapExterior H K).obj.toFunctor.map (𝟙 p ×ₘ g) =
      U.tensor.obj.toFunctor.map (H.obj.toFunctor.map (𝟙 p) ×ₘ K.obj.toFunctor.map g) := rfl
  simp only [l, r, Category.assoc, K.obj.toFunctor.map_id, H.obj.toFunctor.map_id,
    ← U.tensor.obj.toFunctor.map_comp_assoc,
    ← U.tensor.obj.toFunctor.map_comp, prod_comp, CategoryTheory.Prod.mkHom, Category.id_comp]
  rfl

/-- The tensor of two composites agrees with composition of the tensors. -/
def mapComposite :
    (T.mapModuleFunctors S F G).obj ⋙ J ≅ (T.mapModuleFunctors U FH GK).obj :=
  T.isoOfRestriction ⟨_, rightExactLinear_comp k R
    (T.mapModuleFunctors S F G).property (S.mapModuleFunctors U H K).property⟩
    (T.mapModuleFunctors U FH GK)
    ((BalancedBifunctor.postcomposition J).mapIso (T.mapModuleFunctorsIso S F G) ≪≫
      S.compositeExterior U F G H K ≪≫ (T.mapModuleFunctorsIso U FH GK).symm)

/-- On exterior objects the compositor is the successive application
of the two defining comparisons. -/
@[reassoc] theorem mapComposite_app (m : M) (n : N) :
    (T.mapComposite S U F G H K).hom.app (T.tensor.obj.toFunctor.obj (m,n)) ≫
      (T.mapModuleFunctorsApp U FH GK m n).hom =
    (J).map (T.mapModuleFunctorsApp S F G m n).hom ≫
      (S.mapModuleFunctorsApp U H K (F.obj.toFunctor.obj m) (G.obj.toFunctor.obj n)).hom := by
  rw [mapComposite, isoOfRestriction_app]
  change ((J).map (T.mapModuleFunctorsApp S F G m n).hom ≫
    (S.mapModuleFunctorsApp U H K (F.obj.toFunctor.obj m) (G.obj.toFunctor.obj n)).hom ≫
    (T.mapModuleFunctorsApp U FH GK m n).inv) ≫ _ = _
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end CatLib.RelativeDeligneTensorProduct
