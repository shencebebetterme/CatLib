/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:34:34 +08:00
-/
import papers.P2019_Etingof_Ostrik_Semisimplification.Main

/-! # Tensor functors and the Karoubian and spherical trace quotients -/

open CatLib CategoryTheory MonoidalCategory FusionCenter
open CategoricalGroupAction EquivariantObject
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
attribute [local instance] Abelian.hasFiniteBiproducts

section Target
variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [TensorCategory k D]
    (p : PivotalStructure C) (q : PivotalStructure D)
    (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k]
    (u : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (h : PivotalPair.Preserves F p q)

-- No Hom-finiteness or abelian structure on the source.
include h u in
example : (p.cyclicTrace k).KillsNilpotents :=
  h.killsNilpotents u.2 (IsTensorCategory.unit_scalars (k := k) (C := D)).1
    (q.cyclicTrace k).killsNilpotents_of_abelian

include h u in
example (X Y : (p.cyclicTrace k).Quot) : FiniteDimensional k (X ⟶ Y) := by
  have : FiniteDimensional k (F.obj X.as ⟶ F.obj Y.as) := LocallyFinite.hom_finite _ _
  exact h.quotient_hom_finite u.2 (IsTensorCategory.unit_scalars (k := k) (C := D)).1 X Y
end Target

section Comparison
variable (k : Type*) [Field k] [IsAlgClosed k] {C G : Type*} [Category* C]
    [TensorCategory k C] [Group G] [Fintype G] [NeZero (Fintype.card G : k)]
    [CategoricalGroupAction G C] [TensorGroupAction k G C] (p : PivotalStructure C)
    (s : p.IsTraceSpherical) (hp : ∀ g : G, PivotalPair.Preserves (act C g) p p)
local notation "u" => IsTensorCategory.unit_scalars (k := k) (C := C)

example : letI := p.sphericalSemisimplification k s
    ∀ X : (p.cyclicTrace k).Quot, IsFiniteSemisimple X :=
  p.sphericalSemisimplification_semisimple k s

example {X Y : EquivariantObject G C} (f : X ⟶ Y) :
    f ∈ ((equivariantPivot p hp).cyclicTrace k).radical _ _ ↔
    f.hom ∈ (p.cyclicTrace k).radical _ _ := negligible_iff k p u hp f

-- Both quotients carry the projected tensor, and no finiteness of
-- simple classes or of the set of objects is assumed.
example :
    letI := tensorCategory k G C
    letI := (equivariantPivot p hp).sphericalSemisimplification k (equivariantPivot_spherical p hp s)
    letI := p.sphericalSemisimplification k s
    letI := p.trace_tensorStable k s
    letI := semisimplificationAction k p u hp
    letI := semisimplificationTensorAction k p u hp
    letI := tensorCategory k G (p.cyclicTrace k).Quot
    ∃ J : ((equivariantPivot p hp).cyclicTrace k).Quot ⥤ EquivariantObject G (p.cyclicTrace k).Quot,
      J.IsEquivalence ∧ J.Linear k ∧ Nonempty J.Monoidal :=
  ⟨semisimplificationComparison k p u hp, semisimplification_commutes k p s hp⟩
end Comparison

section Index
variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [TensorCategory k C] [TensorCategory k D] (p : PivotalStructure C) (q : PivotalStructure D)
    {F : C ⥤ D} [F.Monoidal] [F.Additive] [F.Linear k] {R : D ⥤ C} (a : F ⊣ R)
    (nz : p.scalarDim k (R.obj (𝟙_ D)) ≠ 0)
    (sc : ∀ V, p.scalarDim k (R.obj V) = p.scalarDim k (R.obj (𝟙_ D)) * q.scalarDim k V)

include a nz sc
example (X : C) : q.scalarDim k (F.obj X) = p.scalarDim k X := p.scalarDim_map k q a nz sc X

example {X Y : C} (f : X ⟶ Y) (hf : f ∈ (p.cyclicTrace k).radical X Y) :
    F.map f ∈ (q.cyclicTrace k).radical _ _ := p.map_negligible k q a nz sc f hf

example (hp : p.IsTraceSpherical) (hq : q.IsTraceSpherical) :
    letI := p.trace_tensorStable k hp
    letI := q.trace_tensorStable k hq
    let J := p.semisimplifiedFunctor k q a nz sc
    Nonempty J.Monoidal ∧ J.Linear k ∧
      ∀ {X Y : C} (f : X ⟶ Y),
        J.map ((p.cyclicTrace k).project.map f) = (q.cyclicTrace k).project.map (F.map f) :=
  ⟨⟨p.semisimplifiedMonoidal k q a nz sc hp hq⟩, inferInstance, fun _ => rfl⟩
end Index

#print axioms PivotalStructure.sphericalSemisimplification
#print axioms PivotalStructure.sphericalSemisimplification_semisimple
#print axioms PivotalStructure.sphericalSemisimplification_fusion_iff
#print axioms CyclicTrace.killsNilpotents_of_abelian
#print axioms CyclicTrace.hom_finite_of_kernel
#print axioms FusionCenter.PivotalPair.Preserves.leftTrace
#print axioms FusionCenter.PivotalPair.Preserves.rightTrace
#print axioms FusionCenter.PivotalPair.Preserves.leftTrace_zero_iff
#print axioms FusionCenter.PivotalPair.Preserves.killsNilpotents
#print axioms FusionCenter.PivotalPair.Preserves.negligible_of_map_zero
#print axioms FusionCenter.PivotalPair.Preserves.quotient_hom_finite
#print axioms ActionStable.quotientAction
#print axioms ActionStable.monoidalAction
#print axioms EquivariantObject.projectFunctor
#print axioms EquivariantObject.projectFunctorMonoidal
#print axioms EquivariantObject.idempotentComplete
#print axioms EquivariantObject.finiteBiproducts
#print axioms CyclicTrace.Invariant.stable
#print axioms CyclicTrace.Invariant.average_pairing
#print axioms CyclicTrace.Invariant.mem_radical_iff
#print axioms CyclicTrace.projectFunctor_full
#print axioms CyclicTrace.Invariant.comparison_faithful
#print axioms CyclicTrace.projectedFreeCofan
#print axioms CyclicTrace.project_retract
#print axioms CyclicTrace.Invariant.comparison_equivalence
#print axioms EquivariantObject.dual_action
#print axioms EquivariantObject.bidual_action
#print axioms EquivariantObject.equivariantPivot
#print axioms EquivariantObject.equivariantPivot_leftTrace
#print axioms EquivariantObject.equivariantPivot_rightTrace
#print axioms EquivariantObject.equivariantPivot_spherical
#print axioms PivotalStructure.invariant
#print axioms EquivariantObject.negligible_iff
#print axioms EquivariantObject.semisimplificationAction
#print axioms EquivariantObject.semisimplificationTensorAction
#print axioms EquivariantObject.semisimplificationComparison
#print axioms EquivariantObject.semisimplificationComparison_map
#print axioms EquivariantObject.semisimplificationComparisonMonoidal
#print axioms EquivariantObject.karoubian_semisimplification_commutes
#print axioms EquivariantObject.tensorCategory
#print axioms EquivariantObject.semisimplification_commutes
#print axioms CyclicTrace.zero_of_indecomposable_dimensions
#print axioms CyclicTrace.trace_scaling
#print axioms CyclicTrace.trace_scaling_abelian
#print axioms TensorFunctor.projectionNatIso
#print axioms TensorFunctor.inducedTensorNatIso
#print axioms PivotalStructure.scalarTrace
#print axioms PivotalStructure.scalarDim
#print axioms PivotalStructure.scalarTrace_scaling
#print axioms PivotalStructure.functorIndex
#print axioms PivotalStructure.DimensionScaling
#print axioms PivotalStructure.scalarDim_map
#print axioms PivotalStructure.induced_negligible
#print axioms PivotalStructure.trace_rightAdjoint
#print axioms PivotalStructure.map_negligible
#print axioms CyclicTrace.lift
#print axioms TensorStable.liftMonoidal
#print axioms CyclicTrace.descendFunctor
#print axioms PivotalStructure.semisimplifiedFunctor
#print axioms PivotalStructure.semisimplifiedMonoidal
