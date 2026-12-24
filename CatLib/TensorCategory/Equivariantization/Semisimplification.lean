/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:30:25 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.PivotalTrace
public import CatLib.TensorCategory.Equivariantization.TraceEquivalence
public import CatLib.TensorCategory.Pivotal.KaroubianSemisimplification

/-! # Equivariantization commutes with semisimplification

Etingof–Ostrik, Proposition 3.15 and Remark 3.17. Descent of the action,
the comparison and its tensor structure use the given pivot and the
quotient categories themselves. The equivalence is linear on morphisms
and carries the original projected tensor product.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory Limits FusionCenter CategoricalGroupAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
variable (k : Type*) [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (p : PivotalStructure C) (unit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    {G : Type*} [Group G] [CategoricalGroupAction G C] [TensorGroupAction k G C]
    (hp : ∀ g : G, PivotalPair.Preserves (act C g) p p)
local notation "T" => p.cyclicTrace k
local notation "S" => PivotalStructure.cyclicTrace (equivariantPivot p hp) k
local notation "Q" => CyclicTrace.Quot (p.cyclicTrace k)

/-- The induced coherent action on the semisimplification. -/
@[instance_reducible] def semisimplificationAction : CategoricalGroupAction G Q := by
  letI := p.stable_action k unit hp
  exact ActionStable.quotientAction (Discrete G) (T).relation

variable [HasFiniteBiproducts C]

/-- Each projected action functor is a linear tensor autoequivalence. -/
@[instance_reducible] def semisimplificationTensorAction [TensorStable (p.cyclicTrace k).relation] :
    letI := semisimplificationAction k p unit hp
    TensorGroupAction k G Q := by
  letI := p.stable_action k unit hp
  letI := ActionStable.quotientAction (Discrete G) (T).relation
  exact {
    toMonoidalGroupAction := ActionStable.monoidalAction G (T).relation
    linear := (T).quotient_act_linear G }

variable [Fintype G] [NeZero (Fintype.card G : k)]

/-- Project the equivariance isomorphisms and the underlying intertwiners. -/
abbrev semisimplificationComparison :
    letI := semisimplificationAction k p unit hp
    (S).Quot ⥤ EquivariantObject G Q := by
  letI := p.stable_action k unit hp
  exact (p.invariant k unit hp).comparison (S) (trace_zero_iff k p hp)

local notation "J" => semisimplificationComparison k p unit hp

/-- The comparison takes the class of an intertwiner to the class
of its underlying morphism. -/
@[simp] theorem semisimplificationComparison_map {X Y : EquivariantObject G C} (f : X ⟶ Y) :
    letI := semisimplificationAction k p unit hp
    ((J).map ((S).project.map f)).hom = (T).project.map f.hom := rfl

/-- The original tensor comparison descends to the two quotients. -/
@[instance_reducible] def semisimplificationComparisonMonoidal
    [TensorStable (p.cyclicTrace k).relation] :
    letI := semisimplificationAction k p unit hp
    letI := semisimplificationTensorAction k p unit hp
    letI := tensorStable k p unit hp
    (J).Monoidal := by
  letI := p.stable_action k unit hp
  letI := ActionStable.quotientAction (Discrete G) (T).relation
  letI := ActionStable.monoidalAction G (T).relation
  letI := tensorStable k p unit hp
  exact inferInstanceAs ((p.invariant k unit hp).comparison (S) (trace_zero_iff k p hp)).Monoidal

section General
variable [IsIdempotentComplete C] [fin : ∀ X : C, FiniteDimensional k (X ⟶ X)]

/-- The comparison is an equivalence before imposing either of the
trace hypotheses of Theorem 2.6. -/
theorem semisimplificationComparison_equivalence :
    letI := semisimplificationAction k p unit hp
    (J).IsEquivalence := by
  let := p.stable_action k unit hp
  exact (p.invariant k unit hp).comparison_equivalence (S) (trace_zero_iff k p hp)

variable [IsAlgClosed k] (hn : (p.cyclicTrace k).KillsNilpotents)
    (hd : ∀ A : C, Indecomposable A → (p.leftTrace (𝟙 A) = 0 ↔ p.rightTrace (𝟙 A) = 0))

/-- Remark 3.17. For a Karoubian pivotal source satisfying the two trace
conditions, the comparison is a linear tensor equivalence. -/
theorem karoubian_semisimplification_commutes :
    letI := p.karoubian_tensorStable k hn hd
    letI := semisimplificationAction k p unit hp
    letI := semisimplificationTensorAction k p unit hp
    letI := tensorStable k p unit hp
    (J).IsEquivalence ∧ (J).Linear k ∧ Nonempty (J).Monoidal := by
  let := p.karoubian_tensorStable k hn hd
  let := p.stable_action k unit hp
  let := ActionStable.quotientAction (Discrete G) (T).relation
  exact ⟨semisimplificationComparison_equivalence k p unit hp,
    inferInstanceAs (((p.invariant k unit hp).comparison (S) (trace_zero_iff k p hp)).Linear k),
    ⟨semisimplificationComparisonMonoidal k p unit hp⟩⟩

end General
end CatLib.EquivariantObject
