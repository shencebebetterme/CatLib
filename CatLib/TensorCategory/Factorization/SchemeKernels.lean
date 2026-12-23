/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 22:37:01 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.ConvolutionKernel

/-! # Untwisted tensor structure for coordinate cocycles with trivial associator -/

@[expose] public section
noncomputable section
namespace CatLib.CoordinateCocycle
open FiniteTensorCategory CategoryTheory MonoidalCategory FiniteModuleRep QuasiBialgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 65536
universe u
variable {k A B : Type u} [Field k] [CommRing A] [CommRing B]
    [HopfAlgebra k A] [HopfAlgebra k B] {ω : CoordinateCocycle k A}
local notation "R" => FiniteModuleRep k A

private theorem tensor_ext {C : Type*} [Category* C] {x y : MonoidalCategory C}
    (e : x.toMonoidalCategoryStruct = y.toMonoidalCategoryStruct) : x = y := by
  cases x; cases y; cases e; rfl

theorem ordinary (one : ω.val = 1) :
    ω.quasi.monoidalCategory = (inferInstance : MonoidalCategory (R)) := by
  have e : ω.quasi.associatorIso = fun X Y Z : (R) => α_ X Y Z := by
    funext X Y Z
    apply Iso.ext
    apply hom_ext
    exact ω.quasi.forget_associator one X Y Z
  apply tensor_ext
  exact congrArg (fun a => { (FiniteModuleRep.monoidalStruct (k:=k) (A:=A)) with associator := a }) e

section
variable {C : Type*} [Category* C] {x y : MonoidalCategory C}

def changeTensor (e : x = y) (T : @Mon C _ x) : @Mon C _ y := e ▸ T

private theorem changeTensor_simple [Preadditive C]
    [@MonoidalPreadditive C _ _ x] [@MonoidalPreadditive C _ _ y]
    (e : x = y) (T : @Mon C _ x)
    (ht : letI := x; Simple (RightModules.regular T.X)) :
    letI := y
    Simple (RightModules.regular (changeTensor e T).X) := by
  subst y
  exact ht

end

/-- The neutral three-cocycle on a finite group scheme. -/
def neutral (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A] : CoordinateCocycle k A :=
  ⟨1,(ofBialgebra k A).pentagon,(ofBialgebra k A).normalized⟩

/-- A normalized two-cocycle on the subgroup gives a trivialization
for the neutral three-cocycle on the group. -/
def subgroupCocycle (f : A →ₐc[k] B) (ψ : (ofBialgebra k B).Twist)
    (d : boundary (ψ.J⁻¹) = 1) : (neutral k A).Trivialization f :=
  ⟨ψ, by rw [d]; simp [neutral]⟩

namespace Trivialization
variable [FiniteDimensional k A] [FiniteDimensional k B]
    {f : A →ₐc[k] B} (t : ω.Trivialization f) (one : ω.val = 1)

def ordinaryAlgebra (one : ω.val = 1) : Mon (R) :=
  changeTensor (ordinary one) t.algebra

variable [IsAlgClosed k]
attribute [local instance] Standard.tensor

theorem ordinary_simple (hf : Function.Surjective f) :
    Simple (RightModules.regular (t.ordinaryAlgebra one).X) := by
  let := ω.sheaves.monoidalPreadditive
  exact changeTensor_simple (ordinary one) t.algebra (t.simple_regular hf)

/-- Basak–Gelaki Example 6.2(1). The kernel is Rep(G), the module
consists of k[G]–k^ψ[L] bimodules, and the quotient may be arbitrary. -/
theorem representation_kernel (hf : Function.Surjective f) :
    Standard.MixedFactors k A (t.ordinaryAlgebra one) := by
  let := t.ordinary_simple one hf
  exact Standard.mixed_factors k A (t.ordinaryAlgebra one)

end Trivialization

theorem subgroup_representation [IsAlgClosed k] [FiniteDimensional k A] [FiniteDimensional k B]
    (f : A →ₐc[k] B) (hf : Function.Surjective f)
    (ψ : (ofBialgebra k B).Twist) (d : boundary (ψ.J⁻¹) = 1) :
    Standard.MixedFactors k A ((subgroupCocycle f ψ d).ordinaryAlgebra rfl) :=
  (subgroupCocycle f ψ d).representation_kernel rfl hf
end CatLib.CoordinateCocycle
