/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:14:03 +08:00
-/
module

public import CatLib.FusionCategory.Center.AdjunctionMultiplicities
public import CatLib.Modular.SplitCriterion

/-! # The dimension index of a spherical adjunction

The multiplicities of the adjoints are transposes. Pairing their rows
and columns with the spherical dimensions gives the global dimension
formula even when some of the simple dimensions have different signs.
-/

public section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
  [FusionCategory k C] [FusionCategory k D]

/-- If the left adjoint preserves dimensions of simples and the right
adjoint scales dimensions by a constant, that constant is the index. -/
theorem globalDim_of_spherical_adjunction
    (p : PivotalStructure C) (q : PivotalStructure D) (hp : p.IsSpherical) (hq : q.IsSpherical)
    (F : C ⥤ D) [F.Additive] [F.Linear k] (U : D ⥤ C) (adj : F ⊣ U)
    (hf : ∀ X : C, Simple X → pivotalDimension k q (F.obj X) = pivotalDimension k p X)
    (hu : ∀ Y : D, pivotalDimension k p (U.obj Y) =
      pivotalDimension k q Y * pivotalDimension k p (U.obj (𝟙_ D))) :
    globalDim k D * pivotalDimension k p (U.obj (𝟙_ D)) = globalDim k C := by
  let := SimpleClass.fintype k C
  let := SimpleClass.fintype k D
  rw [FusionCategory.intrinsicDim_eq k D (fun i => q.iso.app i.rep),
    FusionCategory.intrinsicDim_eq k C (fun i => p.iso.app i.rep),
    spherical_dimension_sum k q hq, spherical_dimension_sum k p hp, Finset.sum_mul]
  calc
    _ = ∑ j : SimpleClass D, ∑ i : SimpleClass C,
        (restrictionCoeff k F j i : k) * pivotalDimension k q j.rep * pivotalDimension k p i.rep := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sq, mul_assoc, ← hu, pivotalDimension_sum_simples k p, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [adjoint_multiplicity k adj, ← mul_assoc, mul_comm (pivotalDimension k q j.rep)]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold restrictionCoeff
      rw [← Finset.sum_mul, ← pivotalDimension_sum_simples, hf i.rep inferInstance, sq]

end CatLib
