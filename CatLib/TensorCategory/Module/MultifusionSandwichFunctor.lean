/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:42:28 +08:00
-/
module

public import CatLib.FusionCategory.DeligneMatrixFunctor
public import CatLib.CategoryTheory.Abelian.RightExactFunctorSums
public import CatLib.CategoryTheory.Abelian.BasicFiber
public import CatLib.TensorCategory.Module.SandwichPair

/-! # Extending the regular action to the multifusion Deligne product -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite Limits
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- Reversing the tensor product preserves semisimplicity and the finite
multitensor structure, with the original category and morphisms. -/
@[instance_reducible] def MultifusionCategory.reverseTensor (k : Type*) [Field k] (C : Type*)
    [Category* C] [MultifusionCategory k C] : MultifusionCategory k Cᴹᵒᵖ := by
  letI := FiniteMultitensorCategory.reverseTensor k C
  let e := unmopEquiv C
  let : e.functor.Additive := inferInstanceAs (unmopFunctor C).Additive
  have ss := isFiniteSemisimple_of_equivalence e (IsMultifusionCategory.semisimple k)
  exact { (inferInstance : FiniteMultitensorCategory k Cᴹᵒᵖ) with
    toIsMultifusionCategory := { semisimple := ss } }

namespace InternalHochschild
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] (C : Type (u+1)) [Category.{u} C]
    [MultifusionCategory k C]
attribute [local instance] MultifusionCategory.reverseTensor DeligneTensorProduct.multifusionProductCategory

local notation "E" => DeligneTensorProduct.FusionProduct k C Cᴹᵒᵖ
local notation "J" => (DeligneTensorProduct.ofMultifusionMatrix k C Cᴹᵒᵖ).tensor.obj

/-- The endofunctor representation of the enveloping category, together
with its tensor-natural identification on exterior pairs. -/
structure SandwichRepresentation where
  functor : E ⥤ RightExactLinearFunctor k C C
  [additive : functor.Additive]
  [linear : functor.Linear k]
  [monoidal : functor.Monoidal]
  compare : J ⋙ functor ≅ pureSandwich k C
  [compareMonoidal : compare.hom.IsMonoidal]

attribute [instance] SandwichRepresentation.additive SandwichRepresentation.linear
  SandwichRepresentation.monoidal SandwichRepresentation.compareMonoidal

/-- The sandwich functor on pairs extends linearly to finite sums. -/
def multifusionSandwichRepresentation : SandwichRepresentation k C := by
  let := FiniteAbelianCategory.essentiallySmall k C
  let := RightExactLinearFunctor.locallySmall k (C := C) (D := C)
  exact Classical.choice (show Nonempty (SandwichRepresentation k C) from by
    obtain ⟨G,a,b,m,i,hi⟩ := DeligneTensorProduct.exists_monoidal_of_pairs k (pureSandwich k C)
    exact ⟨{ functor := G, additive := a, linear := b, monoidal := m,
             compare := i, compareMonoidal := hi }⟩)

end InternalHochschild
end CatLib
