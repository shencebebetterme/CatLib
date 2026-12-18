/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 11:51:41 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.Dominance
public import CatLib.TensorCategory.Module.BalancedChange
public import CatLib.TensorCategory.Module.BalancedLeftAction
public import CatLib.TensorCategory.Module.RelativeUniversal
public import CatLib.TensorCategory.Module.RestrictedEvaluation

/-! # The balanced induction pairing of a relative sequence -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace RelativeSequence
open ModuleWeight ModuleInternalHom

universe l v
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C M N)
open scoped MonoidalRightAction CategoryTheory.Prod
open Functor.LaxLeftLinear Functor.LeftLinear
variable (lin : letI := RestrictAction.action i N; (slice T).LeftLinear A)

def lineator (x : A) (m : M) :
    i.obj x ⊙ₗ (slice T).obj m ≅ (slice T).obj (x ⊙ₗ m) := by
  letI := RestrictAction.action i N
  letI : (slice T).LeftLinear A := lin
  exact μₗIso (slice T) x m

def pairing :
    letI := RestrictAction.right i B
    RightExactBalancedFunctor A B M N k := by
  letI := RestrictAction.right i B
  letI := RestrictAction.action i N
  let L : ModuleFunctor A M N := { toFunctor := slice T, linear := lin }
  let R : RightExactBalancedFunctor A B N N k :=
    ⟨(BalancedBifunctor.leftAction B N).changeBase i,
      BalancedBifunctor.rightExact_leftAction B N k
        (fun n => ⟨inferInstanceAs (PreservesFiniteColimits (actionRight B n)),inferInstance⟩) (fun X => ⟨(actionLeft_exact X).2,inferInstance⟩)⟩
  exact ⟨R.obj.pullLeft L,BalancedBifunctor.pullLeft_rightExact L k (T.tensor.property.2 (𝟙_ C)) R⟩

def evaluate {m n : M} {H : A} (t : ModuleInternalHom A m n H) :
    i.obj H ⊙ₗ (slice T).obj m ⟶ (slice T).obj n :=
  (lineator i T lin H m).hom ≫ (slice T).map t.eval

omit [IsAlgClosed k] [FiniteAbelianCategory k M] [FiniteAbelianCategory k N]
  [LinearModuleCategory A M k] [LinearModuleCategory B N k] [i.Additive] [IsTensorFunctor k i] in
theorem evaluate_natural {m n : M} {H X : A} (t : ModuleInternalHom A m n H) (f : X ⟶ H) :
    (i.map f ⊵ₗ (slice T).obj m) ≫ evaluate i T lin t =
      (lineator i T lin X m).hom ≫ (slice T).map (actingHomEquiv t X f) := by
  let := RestrictAction.action i N
  let : (slice T).LeftLinear A := lin
  have h : (i.map f ⊵ₗ (slice T).obj m) ≫ (lineator i T lin H m).hom =
      (lineator i T lin X m).hom ≫ (slice T).map (f ⊵ₗ m) :=
    μₗ_naturality_left (slice T) f m
  unfold evaluate
  rw [← Category.assoc,h,Category.assoc,← (slice T).map_comp]
  exact congrArg (fun g => (lineator i T lin X m).hom ≫ (slice T).map g) (t.homEquiv_eq f).symm

omit [IsAlgClosed k] [FiniteAbelianCategory k M] [FiniteAbelianCategory k N]
  [LinearModuleCategory A M k] [i.Additive] [IsTensorFunctor k i] in
theorem contract {m n : M} {H : A} {X Y : B} (t : ModuleInternalHom A m n H)
    (f : X ⟶ Y ⊗ i.obj H) :
    letI := RestrictAction.right i B
    (pairing i T lin).obj.contract H f t.eval =
      (f ⊙ₗₘ 𝟙 ((slice T).obj m)) ≫ (αₗ Y (i.obj H) ((slice T).obj m)).hom ≫
        (𝟙 Y ⊙ₗₘ evaluate i T lin t) := by
  let := RestrictAction.right i B
  change (f ⊙ₗₘ (slice T).map (𝟙 m)) ≫
    ((αₗ Y (i.obj H) ((slice T).obj m)).hom ≫ (𝟙 Y ⊙ₗₘ (lineator i T lin H m).hom)) ≫
    (𝟙 Y ⊙ₗₘ (slice T).map t.eval) = _
  rw [(slice T).map_id,Category.assoc,id_actionHom,id_actionHom,id_actionHom,
    ← actionHomRight_comp]
  rfl

end RelativeSequence
end CatLib
