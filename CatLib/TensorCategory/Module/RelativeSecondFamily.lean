/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 21:14:29 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeSecondFull
public import CatLib.TensorCategory.Module.Precomposition

/-! # The second action on a family of restricted module functors -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeDeligneTensorProduct
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C B : Type*} [Category* C] [Category* B]
    [MonoidalCategory C] [MonoidalCategory B]
    {M N P : Type u} [Category.{v} M] [Category.{v} N] [Category.{v} P]
    [Abelian M] [Abelian N] [Abelian P] [Linear k M] [Linear k N] [Linear k P]
    [MonoidalRightAction C M] [MonoidalLeftAction C N]
    (T : RelativeDeligneTensorProduct.{v,u} (C := C) (M := M) (N := N) (P := P) k)
    (F : B ⥤ DualModuleCategory Cᴹᵒᵖ M k) [F.Monoidal]
local notation "J" => T.tensor.obj.toFunctor
local notation "H" => RightExactModuleFunctor C N N k
local notation "G" => RightExactModuleFunctor Cᴹᵒᵖ M M k
local notation "R" => T.secondEnd
local notation "S" => T.firstEnd
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {A : Type*} [Category* A] [MonoidalCategory A] (i : A ⥤ B) [i.Monoidal]
    {K : Type*} [Category* K] [MonoidalLeftAction A K]

def sliceFamily :
    letI := RestrictAction.action F M
    letI := T.firstAction F
    letI := RestrictAction.action i M
    letI := RestrictAction.action i P
    ∀ (_ : ModuleFunctor A K M), N ⥤ ModuleFunctor A K P := by
  let := RestrictAction.action F M
  let := T.firstAction F
  let := RestrictAction.action i M
  let := RestrictAction.action i P
  intro I
  exact T.firstFamily F ⋙ RestrictAction.restriction i M P ⋙ I.precompose P

def sliceMap (Y : H) :
    letI := RestrictAction.action F M
    letI := T.firstAction F
    letI := RestrictAction.action i M
    letI := RestrictAction.action i P
    ∀ (I : ModuleFunctor A K M),
      T.sliceFamily F i I ⋙ (RestrictAction.restrict i ((T.secondLift F).obj Y).obj).postcompose K ≅
      Y.obj.toFunctor ⋙ T.sliceFamily F i I := by
  let := RestrictAction.action F M
  let := T.firstAction F
  let := RestrictAction.action i M
  let := RestrictAction.action i P
  intro I
  let L := T.sliceFamily F i I
  let Q := RestrictAction.restrict i ((T.secondLift F).obj Y).obj
  let e (n : N) : ((L.obj n).comp Q).toFunctor ≅ (L.obj (Y.obj.toFunctor.obj n)).toFunctor :=
    NatIso.ofComponents (fun k => (T.secondIso Y (I.toFunctor.obj k) n))
      (fun f => T.second_first Y (I.toFunctor.map f) n)
  have h (n : N) : IsModuleNatTrans A (e n).hom := by
    intro X k
    let m := I.toFunctor.obj k
    let a := μₗ I.toFunctor X k
    let x := i.obj X
    let U := (R).obj Y
    change ((T.interchange F x Y).hom.app ((J).obj (m,n)) ≫
      U.map ((T.firstPoint F x m n).hom ≫ (J).map (a ×ₘ 𝟙 n))) ≫
      (T.secondIso Y (I.toFunctor.obj (X ⊙ₗ k)) n).hom =
      x ⊴ₗ (T.secondIso Y m n).hom ≫ (T.firstPoint F x m (Y.obj.toFunctor.obj n)).hom ≫
        (J).map (a ×ₘ 𝟙 _)
    unfold U
    rw [CategoryTheory.Functor.map_comp,Category.assoc,Category.assoc,second_first,
      ← Category.assoc (((R).obj Y).map _),← Category.assoc,interchange_app,Category.assoc]
  refine NatIso.ofComponents (fun n => ModuleFunctor.isoMk (e n) (h n) ((h n).inv (e n))) ?_
  intro n n' f
  apply ModuleFunctor.Hom.ext
  ext k
  exact T.second_naturality Y (𝟙 (I.toFunctor.obj k)) f

end CatLib.RelativeDeligneTensorProduct
