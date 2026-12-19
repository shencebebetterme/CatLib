/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 20:56:54 +08:00
-/
module

public import CatLib.TensorCategory.Module.FreeRelativeProduct
public import CatLib.TensorCategory.RelativeSequence.FromKernel

/-! # Base change of a free right module by an arbitrary left module -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.ExteriorRight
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
set_option backward.isDefEq.respectTransparency false
variable {k : Type v} [Field k] {C M : Type*} {N : Type (v+1)}
    [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [Abelian N] [Linear k N]
    (T : DeligneTensorProduct.{v,v+1} k C M N)

@[instance_reducible] def regularRight : MonoidalRightAction C N := by
  let := rightAction T
  exact MonoidalRightAction.rightActionOfMonoidalOppositeLeftAction C N

theorem regularFree :
    letI := regularRight T
    FreeBalanced.Free.{v,v+1} k C (slice T) := by
  let := rightAction T
  let := regularRight T
  refine ⟨T,⟨(NatIso.ofComponents (F := FreeBalanced.pure C (slice T)) (G := T.tensor.obj)
    (fun p => sliceComp T p.1 p.2) ?_).symm⟩⟩
  rintro ⟨X,m⟩ ⟨Y,n⟩ ⟨f,g⟩
  have a :
      (f.mop ⊵ₗ (slice T).obj m) ≫ (sliceComp T Y m).hom =
        (sliceComp T X m).hom ≫ T.tensor.obj.map (f ×ₘ 𝟙 m) :=
    NatTrans.congr_app ((sliceIso T).hom.naturality f) m
  have b : mop Y ⊴ₗ (slice T).map g ≫ (sliceComp T Y n).hom =
      (sliceComp T Y m).hom ≫ T.tensor.obj.map (𝟙 Y ×ₘ g) :=
    ((sliceIso T).hom.app Y).naturality g
  change (f.mop ⊙ₗₘ (slice T).map g) ≫ (sliceComp T Y n).hom =
    (sliceComp T X m).hom ≫ T.tensor.obj.map (f ×ₘ g)
  rw [actionHom_def,Category.assoc,b,← Category.assoc,a,Category.assoc,
    ← T.tensor.obj.map_comp]
  congr 2
  ext <;> simp

theorem regularRex :
    letI := regularRight T
    ∀ X : C, rightExactLinear k N N (MonoidalRightAction.actionRight N X) :=
  rex T

variable {L W : Type (v+1)} [Category.{v} L] [Category.{v} W]
    [Abelian L] [Linear k L] [Abelian W] [Linear k W]
    [MonoidalLeftAction C L] [LinearModuleCategory C L k]
    (V : DeligneTensorProduct.{v,v+1} k L M W)

def base :
    letI := regularRight T
    RelativeDeligneTensorProduct.{v,v+1} (C := C) (M := N) (N := L) (P := W) k := by
  let := regularRight T
  exact FreeBalanced.relative (regularFree T) (regularRex T) V

def basePair (l : L) (Y : C) (m : M) :
    letI := regularRight T
    (base T V).tensor.obj.toFunctor.obj (T.tensor.obj.obj (Y,m),l) ≅
      V.tensor.obj.obj (Y ⊙ₗ l,m) := by
  let := regularRight T
  exact ((FreeBalanced.family (regularFree T) V.tensor).obj l).mapIso (sliceComp T Y m).symm ≪≫
    FreeBalanced.cmp (regularFree T) V.tensor l Y m

end CatLib.RelativeSequence.ExteriorRight
