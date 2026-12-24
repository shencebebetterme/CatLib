/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:53:31 +08:00
-/
module

public import CatLib.TensorCategory.Exterior.Resolution
public import CatLib.TensorCategory.Exterior.LinearHom
public import CatLib.CategoryTheory.Homological.Relative.Transport
public import CatLib.CategoryTheory.Homological.Bar.ResolutionIndependence
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Relative Ext of exterior pairs of modules

This form of FGS Proposition 3.10 applies to modules over an algebra
acting on a module category. A braided tensor product of algebras
is a special case.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C N : Type*} [Category* C] [Category* N] [MonoidalCategory C]
  [MonoidalLeftAction C N]
namespace LeftActionModules
attribute [local instance] rightAction
variable {A : C} [MonObj A] {m n : N} {H : C}
  {L L' K K' : LeftActionModules C A}
variable (k : Type*) [Field k] [Abelian C] [Abelian N] [Linear k C] [Linear k N]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [(actionLeft N A).Additive] [(actionLeft N A).Linear k] [PreservesFiniteColimits (actionLeft N A)]
  [(actionRight C m).Linear k] [PreservesFiniteLimits (actionRight C m)]
  [PreservesFiniteColimits (actionRight C m)]
attribute [local instance] exterior_preservesLimits exterior_preservesColimits
variable (h : ModuleInternalHom C m n H) (L K : LeftActionModules C A) (i : ℕ)
open Bar

/-- FGS Proposition 3.10 in the module category realization. -/
def exteriorExtEquiv :
    relativeExt (leftActionMonad N A).adj ((exteriorAt A m).obj L) k ((exteriorAt A n).obj K) i ≃ₗ[k]
      relativeExt (leftActionMonad C A).adj L k (K ⊙ᵣ H) i :=
  let r := resolution (leftActionMonad C A).adj L
  let s := resolution (leftActionMonad N A).adj ((exteriorAt A m).obj L)
  let P := augmented (leftActionMonad C A).adj.counit L
  (Augmented.resolutionEquiv k (exterior_resolves (m := m) r) s (Iso.refl _)
      ((exteriorAt A n).obj K) i).trans
    (P.transfer k (exteriorAt A m) (fun V => exteriorLinearEquiv k h V K)
      (fun _ _ f t => exteriorEquiv_pre h f t) i)

end LeftActionModules

end CatLib
