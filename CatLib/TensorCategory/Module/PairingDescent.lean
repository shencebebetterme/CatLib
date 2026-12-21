/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:24:04 +08:00
-/
module

public import CatLib.TensorCategory.Module.PairingLineators
public import CatLib.TensorCategory.Module.CentralComparisonDescent
public import CatLib.TensorCategory.Module.SliceLineator
public import CatLib.TensorCategory.Module.GeneratorLineators

/-! # Descent of the lineators of a binary pairing

The two lineators induced by a comparison on `B(m,n)` descend using
the balanced universal property. Coherence at a generator follows by
fixing one variable and using the module functor on the other variable.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite Functor.LaxLeftLinear Limits
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe u v

namespace RelativeDeligneTensorProduct
variable {k : Type*} [Field k] {D M N : Type*} {X : Type*} {Y : Type u} [Category* D] [Category* M]
    [Category* N] [Category* X] [Category.{v} Y] [MonoidalCategory D]
    [MonoidalRightAction D M] [MonoidalLeftAction D N]
    [Abelian M] [Abelian N] [Abelian X] [Abelian Y]
    [Linear k M] [Linear k N] [Linear k X] [Linear k Y]
    (T : RelativeDeligneTensorProduct.{v,u} (C := D) (M := M) (N := N) (P := X) k)

/-- Descend a balanced isomorphism with its prescribed value on every pair. -/
theorem exists_iso_of_rightExact {F G : X ⥤ Y}
    (hF : rightExactLinear k X Y F) (hG : rightExactLinear k X Y G)
    (i : T.tensor.obj.postcompose F ≅ T.tensor.obj.postcompose G) :
    ∃ a : F ≅ G, ∀ m n, a.hom.app (T.tensor.obj.toFunctor.obj (m,n)) = i.hom.hom.app (m,n) := by
  let : PreservesFiniteColimits F := hF.1
  let : PreservesFiniteColimits G := hG.1
  let : F.Linear k := hF.2
  let : G.Linear k := hG.2
  exact T.exists_iso_of_restriction i

/-- The family `B(m,n)` detects natural transformations of linear right-exact functors. -/
theorem ext_on_pairs {F G : X ⥤ Y} (hF : rightExactLinear k X Y F) (hG : rightExactLinear k X Y G)
    {a b : F ⟶ G} (h : ∀ i, a.app (T.tensor.obj.toFunctor.obj i) = b.app (T.tensor.obj.toFunctor.obj i)) :
    a = b := by
  let : PreservesFiniteColimits F := hF.1
  let : PreservesFiniteColimits G := hG.1
  let : F.Linear k := hF.2
  let : G.Linear k := hG.2
  exact T.natTrans_ext (fun m n => h (m,n))

end RelativeDeligneTensorProduct

namespace BimoduleTensorProduct
variable {k : Type*} [Field k] {C D E M N : Type*} {X Z : Type u}
    [Category* C] [Category* D] [Category* E]
    [Category* M] [Category* N] [Category.{v} X] [Category.{v} Z]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [MonoidalLeftAction D N] [MonoidalRightAction E N]
    [MonoidalLeftAction C X] [MonoidalRightAction E X]
    [MonoidalLeftAction C Z] [MonoidalRightAction E Z]
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory C E X] [BimoduleCategory C E Z]
    [Abelian M] [Abelian N] [Abelian X] [Abelian Z] [Linear k M] [Linear k N] [Linear k X] [Linear k Z]
    (T : BimoduleTensorProduct.{v,u} k C D E M N X)
    {V : BalancedBifunctor D M N Z} (U : V.OuterActions C E)
    (J : X ⥤ Z) (hJ : rightExactLinear k X Z J)
    (i : T.tensor.obj.postcompose J ≅ V)

local notation "B" => T.tensor.obj
local notation "A₀" => T.toRelativeDeligneTensorProduct
local notation "x" m:max n:max => T.tensor.obj.toFunctor.obj (m,n)
local notation "e" m:max n:max => Iso.app (BalancedBifunctor.forget.mapIso i) (m,n)
include hJ

/-- Descend the action of `C` from the first factor. -/
theorem exists_pair_left (left : ∀ A : C, rightExactLinear k X X (MonoidalLeftAction.actionLeft X A))
    (left' : ∀ A : C, rightExactLinear k Z Z (MonoidalLeftAction.actionLeft Z A)) :
    ∃ l : J.LeftLinear C, letI := l; ∀ A m n,
      μₗ J A (x m n) ≫ J.map (T.outer.leftIso A m n).hom ≫ i.hom.hom.app (A ⊙ₗ m,n) =
        A ⊴ₗ i.hom.hom.app (m,n) ≫ (U.leftIso A m n).hom := by
  choose t ht using fun A => (A₀).exists_iso_of_rightExact
    (rightExactLinear_comp k Z hJ (left' A)) (rightExactLinear_comp k Z (left A) hJ)
    (BalancedBifunctor.pairLeftIso T.outer U J i A)
  let F := T.outer.leftSlice
  let H := U.leftSlice
  let a (n : N) : (F n).toFunctor ⋙ J ≅ (H n).toFunctor :=
    NatIso.ofComponents (fun m => e m n) (fun {_ _} f => i.hom.hom.naturality (f ×ₘ 𝟙 n))
  have h (n : N) (A : C) (m : M) :
      (t A).hom.app ((F n).toFunctor.obj m) ≫ J.map (μₗ (F n).toFunctor A m) ≫ (a n).hom.app (A ⊙ₗ m) =
        A ⊴ₗ (a n).hom.app m ≫ μₗ (H n).toFunctor A m := by
    erw [ht A m n]
    exact ModuleFunctor.inducedLineator_app J (F n) (H n) (fun m => e m n) A m
  refine ⟨leftLinearOfGenerators (B).toFunctor.obj (A₀).ext_on_pairs J hJ left left' t
    (fun {_ _} f y => SliceLineator.naturality _ _ J (a y.2) t (h y.2) f y.1)
    (fun A A' y => SliceLineator.associativity _ _ J (a y.2) t (h y.2) A A' y.1)
    (fun y => SliceLineator.unit _ _ J (a y.2) t (h y.2) y.1), fun A m n => h n A m⟩

/-- Descend the action of `E` from the second factor. -/
theorem exists_pair_right (right : ∀ Y : E, rightExactLinear k X X (MonoidalRightAction.actionRight X Y))
    (right' : ∀ Y : E, rightExactLinear k Z Z (MonoidalRightAction.actionRight Z Y)) :
    ∃ r : J.LeftLinear Eᴹᵒᵖ, letI := r; ∀ Y m n,
      μₗ J (mop Y) (x m n) ≫ J.map (T.outer.rightIso m n Y).hom ≫ i.hom.hom.app (m,n ⊙ᵣ Y) =
        i.hom.hom.app (m,n) ⊵ᵣ Y ≫ (U.rightIso m n Y).hom := by
  choose t ht using fun Y => (A₀).exists_iso_of_rightExact
    (rightExactLinear_comp k Z hJ (right' Y)) (rightExactLinear_comp k Z (right Y) hJ)
    (BalancedBifunctor.pairRightIso T.outer U J i Y)
  let s : ∀ Y : Eᴹᵒᵖ, J ⋙ MonoidalLeftAction.actionLeft Z Y ≅ MonoidalLeftAction.actionLeft X Y ⋙ J :=
    fun Y => t Y.unmop
  let F := T.outer.rightSlice
  let H := U.rightSlice
  let a (m : M) : (F m).toFunctor ⋙ J ≅ (H m).toFunctor :=
    NatIso.ofComponents (fun n => e m n) (fun {_ _} f => i.hom.hom.naturality (𝟙 m ×ₘ f))
  have h (m : M) (Y : Eᴹᵒᵖ) (n : N) :
      (s Y).hom.app ((F m).toFunctor.obj n) ≫ J.map (μₗ (F m).toFunctor Y n) ≫ (a m).hom.app (Y ⊙ₗ n) =
        Y ⊴ₗ (a m).hom.app n ≫ μₗ (H m).toFunctor Y n := by
    erw [ht Y.unmop m n]
    exact ModuleFunctor.inducedLineator_app J (F m) (H m) (fun n => e m n) Y n
  refine ⟨leftLinearOfGenerators (B).toFunctor.obj (A₀).ext_on_pairs J hJ
    (fun Y : Eᴹᵒᵖ => right Y.unmop) (fun Y : Eᴹᵒᵖ => right' Y.unmop) s
    (fun {_ _} f y => SliceLineator.naturality _ _ J (a y.1) s (h y.1) f y.2)
    (fun Y Z y => SliceLineator.associativity _ _ J (a y.1) s (h y.1) Y Z y.2)
    (fun y => SliceLineator.unit _ _ J (a y.1) s (h y.1) y.2), fun Y m n => h m (mop Y) n⟩

end BimoduleTensorProduct
end CatLib
