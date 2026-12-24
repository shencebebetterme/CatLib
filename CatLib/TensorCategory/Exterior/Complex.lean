/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:53:48 +08:00
-/
module

public import CatLib.TensorCategory.Exterior.Resolution
public import CatLib.TensorCategory.Exterior.LinearHom
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The cochain isomorphism for two exterior products
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe v
variable {C N : Type*} [Category.{v} C] [Category.{v} N] [MonoidalCategory C]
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

/-- The cochain isomorphism using the image of the chosen resolution. -/
def exteriorComplexIso (P : Augmented (LeftActionModules C A)) :
    (P.map (exteriorAt A m)).complex k ((exteriorAt A n).obj K) ≅ P.complex k (K ⊙ᵣ H) :=
  HomologicalComplex.Hom.isoOfComponents (fun j =>
    (exteriorLinearEquiv k h (P.obj (j+1)) K).toModuleIso) (by
      intro i j e
      change i+1 = j at e
      subst j
      simp only [Augmented.complex, CochainComplex.of_d]
      ext f : 2
      exact (exteriorEquiv_pre h (P.d (i+1)) f).symm)


end LeftActionModules

end CatLib
