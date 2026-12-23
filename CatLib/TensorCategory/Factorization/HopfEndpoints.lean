/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 19:36:16 +08:00
-/
module

public import CatLib.TensorCategory.Module.FiberDual.Hopf
public import CatLib.TensorCategory.RelativeSequence.Ordinary.Factorization
public import CatLib.TensorCategory.Factorization.ReverseAtAction
public import CatLib.TensorCategory.Factorization.ForwardExistence
public import CatLib.HopfAlgebra.QuantumDouble.CooppositeBidual

/-! # Factorization and extension at the standard Hopf fiber, Basak–Gelaki 5.6 -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite
open scoped MonoidalLeftAction Classical CatLib.FiniteVectorSpaces
open FiniteTensorCategory RelativeSequence
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory FiniteTensorCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k]

/-- Transport the realization of the reverse diagram to a specified action.
The comparison includes both functors and the marking on the same module. -/
theorem Diagram.exists_reverse_at {A C Q D M W : Type (u+1)}
    [Category.{u} A] [Category.{u} C] [Category.{u} Q] [Category.{u} D]
    [Category.{u} M] [Category.{u} W]
    [FiniteTensorCategory k A] [FiniteTensorCategory k C]
    [FiniteTensorCategory k Q] [FiniteTensorCategory k D]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian W] [Linear k W] [FiniteAbelianCategory k W]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k] [uD : MonoidalLeftAction D M]
    (X : Diagram k C A) (c : DualModel k C C Q)
    (S : DeligneTensorProduct.{u,u+1} k Q M W)
    (a : DualModel k A M D) (ta : TransitiveAction A M) (nz : ∃ m : M, ¬ IsZero m)
    (e : a.evalAction = uD) :
    ∃ Z : Extension D S, ∃ x : Induced X c S, x.RepresentsAt a Z := by
  subst uD
  obtain ⟨Z,x,b,f,g,hf,hg,t⟩ := X.exists_reverse c S a ta nz
  exact ⟨Z,x,b,f,g,hf,hg,fun d m => heq_of_eq (t d m)⟩

end CatLib.FiniteFactorization

namespace CatLib.FiniteModuleRep.Standard
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite
open scoped MonoidalLeftAction CatLib.FiniteVectorSpaces RingTheory.LinearMap
open FiniteTensorCategory RelativeSequence FiniteFactorization FiniteFiberFunctor
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory FiniteTensorCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
set_option quotPrecheck false
universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    [IsAlgClosed k] {C W : Type (u+1)} [Category.{u} C] [Category.{u} W]
    [FiniteTensorCategory k C] [Abelian W] [Linear k W] [FiniteAbelianCategory k W]
local notation "R" => FiniteModuleRep k H
local notation "D" => WithConv (Module.Dual k H)
local notation "Q" => FiniteModuleRep k (Coopposite (D))
local notation "M" => (fiber k H).Vec
local notation "J" => TensorExactSequence.Ordinary.rightModel k C
attribute [local instance] QuantumDouble.dualHopfAlgebra finDual dualCop tensor dualTensor

/-- In the dual of a marked extension the two factors are the tensor
reverse of the quotient and representations of the coopposite dual. -/
theorem forward {T : DeligneTensorProduct.{u,u+1} k C (M) W}
    (X : Extension (R) T) :
    ∃ Z : Diagram k Cᴹᵒᵖ (Q), Extension.IsForward (model k H) (J) X Z :=
  Extension.exists_forward (model k H) (J) X
    ((Vec.indecomposable (fiber k H)).transitive k (Vec.exact (fiber k H)))
    ⟨_,Vec.nonzero (fiber k H)⟩

/-- The reverse construction uses ordinary vector spaces with the
standard forgetful action of the coopposite dual. -/
theorem reverse (S : DeligneTensorProduct.{u,u+1} k Cᴹᵒᵖ (M) W) (X : Diagram k C (R)) :
    letI : MonoidalLeftAction (Q) (M) := Vec.action (fiber k (Coopposite (D)))
    ∃ Z : Extension (Q) S, ∃ x : Induced X (J) S, x.RepresentsAt (model k H) Z := by
  let : MonoidalLeftAction (Q) (M) := Vec.action (fiber k (Coopposite (D)))
  exact X.exists_reverse_at (J) S (model k H)
    ((Vec.indecomposable (fiber k H)).transitive k (Vec.exact (fiber k H)))
    ⟨_,Vec.nonzero (fiber k H)⟩ (evaluation k H)

end CatLib.FiniteModuleRep.Standard
