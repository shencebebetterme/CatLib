/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:01:38 +08:00
-/
import CatLib.TensorCategory.Equivariantization.MultiplicityDimension

/-! The scalar kernel and the dimension attached to an irreducible representation. -/

open CategoryTheory CatLib CatLib.CategoricalGroupAction CatLib.EquivariantObject
open CatLib.GrothendieckRing
attribute [local instance] EquivariantObject.isTensorCategory

section Extension

variable (k G : Type*) [Field k] [Group G] {C : Type*} [Category* C]
    [CategoricalGroupAction G C] [Abelian C] [Linear k C] (X : C) [Simple X]

example (split : Function.Bijective (algebraMap k (End X))) :
    GroupExtension kˣ (StabilizerLift G X) (simpleStabilizer G X) :=
  StabilizerLift.groupExtensionOfSplit k G X split

example [IsAlgClosed k] [LocallyFinite k C] [∀ g : G, (act C g).Linear k] :
    (StabilizerLift.proj G X).ker ≤ Subgroup.center (StabilizerLift G X) := by
  rw [← StabilizerLift.range_scalar_eq_ker_proj k G X (split_of_isAlgClosed C k X)]
  exact StabilizerLift.scalar_range_le_center k G X

end Extension

variable (k : Type*) [Field k] [IsAlgClosed k] {G C : Type*} [Group G] [Finite G] [Category* C]
    [CategoricalGroupAction G C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [IsTensorCategory k C] [TensorGroupAction k G C]
    [Fintype (SimpleClass C)] {X : C} [Simple X] {Y : EquivariantObject G C} [Simple Y]
    {V : Type*} [AddCommGroup V] [Module k V]

example (ρ : Representation k (StabilizerLift G X) V) [ρ.IsIrreducible]
    (e : ρ.Equiv (StabilizerLift.multiplicityRepresentation k X Y)) :
    letI := finiteSimpleClasses k G C
    letI := Fintype.ofFinite (SimpleClass (EquivariantObject G C))
    (compositionPositiveBasis k).fpDim (of Y) =
      (Module.finrank k V : ℝ) * (simpleStabilizer G X).index *
        (compositionPositiveBasis k).fpDim (of X) :=
  compositionFPDim_of_stabilizerRepresentation k ρ e

#print axioms StabilizerLift.scalar_injective
#print axioms StabilizerLift.range_scalar_eq_ker_proj
#print axioms StabilizerLift.groupExtensionOfSplit
#print axioms StabilizerLift.groupExtension
#print axioms StabilizerLift.groupExtension_central
#print axioms compositionFPDim_of_stabilizerRepresentation
