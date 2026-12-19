/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 20:59:42 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.FreeBase
public import CatLib.TensorCategory.Module.RelativeFirstAction

/-! # The induced action and the change of base for a relative sequence -/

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
variable {L W : Type (v+1)} [Category.{v} L] [Category.{v} W]
    [Abelian L] [Linear k L] [Abelian W] [Linear k W]
    [MonoidalLeftAction C L] [LinearModuleCategory C L k]
    (V : DeligneTensorProduct.{v,v+1} k L M W)

variable {B : Type*} [Category.{v} B] [FiniteTensorCategory k B]
local notation "P" => base T V
set_option quotPrecheck false
local notation "Z" => (base T V).tensor.obj.toFunctor

theorem baseChange :
    letI := rightAction T
    letI := regularRight T
    ∀ (F : B ⥤ DualModuleCategory Cᴹᵒᵖ N k) [F.Monoidal],
    letI := RestrictAction.action F N
    letI := (base T V).firstAction F
    BaseChange B T V := by
  let := rightAction T
  let := regularRight T
  intro F _
  let := RestrictAction.action F N
  let := (base T V).firstAction F
  intro l
  exact ⟨Prod.sectL N l ⋙ (Z),((P).tensor.property.1 l).1,
    fun X n => ⟨((P).firstPoint F X n l).symm⟩,fun Y m => ⟨basePair T V l Y m⟩⟩

def unitBase :
    letI := regularRight T
    (CategoryTheory.Prod.swap L M ⋙ (slice T).prod (𝟭 L)) ⋙ (Z) ≅ V.tensor.obj := by
  let := regularRight T
  exact FreeBalanced.unitIso (regularFree T) V

theorem base_rex :
    letI := rightAction T
    letI := regularRight T
    ∀ (F : B ⥤ DualModuleCategory Cᴹᵒᵖ N k) [F.Monoidal],
    letI := RestrictAction.action F N
    letI := (base T V).firstAction F
    ∀ [LinearModuleCategory B N k] (w : W), rightExactLinear k B W (actionRight B w) := by
  let := rightAction T
  let := regularRight T
  intro F _
  let := RestrictAction.action F N
  let := (base T V).firstAction F
  intro _ w
  refine V.rex_parameter (curriedAction B W) ((P).first_rex F) ?_ w
  rintro ⟨l,m⟩
  let e := (P).orbitIso F ((slice T).obj m) l
  have d : actionRight B ((Z).obj ((slice T).obj m,l)) ≅
      actionRight B (V.tensor.obj.obj (l,m)) :=
    (curriedAction B W).flip.mapIso ((unitBase T V).app (l,m))
  exact rightExactLinear_of_iso (rightExactLinear_comp k W
    (F := actionRight B ((slice T).obj m)) (G := Prod.sectL N l ⋙ (Z))
    ⟨LinearModuleCategory.rightExact_right (k := k) _,inferInstance⟩ ((P).tensor.property.1 l))
    (e.symm ≪≫ d)

theorem base_linear [LocallyFinite k W] :
    letI := rightAction T
    letI := regularRight T
    ∀ (F : B ⥤ DualModuleCategory Cᴹᵒᵖ N k) [F.Monoidal],
    letI := RestrictAction.action F N
    letI := (base T V).firstAction F
    ∀ [LinearModuleCategory B N k], LinearModuleCategory B W k := by
  let := rightAction T
  let := regularRight T
  intro F _
  let := RestrictAction.action F N
  let := (base T V).firstAction F
  intro _
  let (w : W) : PreservesFiniteColimits (actionRight B w) := (base_rex T V F w).1
  exact {
    additive_left X := rightExactFunctor_le_additiveFunctor _ _ _ ((P).first_rex F X).1
    linear_left X := ((P).first_rex F X).2
    linear_right w := (base_rex T V F w).2
    leftExact_right w := actionRight_preservesFiniteLimits k w
    rightExact_right w := (base_rex T V F w).1 }

end CatLib.RelativeSequence.ExteriorRight
