/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:11:18 +08:00
-/
module

public import CatLib.FusionCategory.Grading.RelativeTransportBraiding
public import CatLib.TensorCategory.Pivotal.DimensionCriterion
public import CatLib.FusionCategory.Grading.RelativeNeutralModularity

/-! # Pivotality of translation through any occupied degree -/

@[expose] public section
noncomputable section
namespace CatLib.SemisimpleGrading
open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] neutralMonoidal relativeRigid relativeIsTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable (k : Type*) [Field k] [IsAlgClosed k] {C G : Type*} [Group G] [Category* C]
    [TensorCategory k C] [SemisimpleMultitensorCategory k C] (γ : SemisimpleGrading k C G)
    (hf : γ.IsFaithful)
local notation "R" => RelativeCenter (ObjectProperty.ι (component k γ 1))
local notation "a" => anchor k γ hf

/-- Canonical coherent action, requiring no global finiteness. -/
@[instance_reducible] def relativeAction : CategoricalGroupAction G R := Crossing.action a

/-- The action is by linear strong tensor autoequivalences. -/
@[instance_reducible] def relativeTensorAction :
    letI := relativeAction k γ hf
    TensorGroupAction k G R := Crossing.tensorAction a

variable (fin : ∀ g : G, Set.Finite {i : SimpleClass C | γ.degree i = g})
    (nz : letI := (neutralTensor k γ).rigidCategory
          TensorCategory.globalDim k (component k γ 1).FullSubcategory ≠ 0)

include fin nz in
/-- The canonical action preserves every pivot, since crossing a simple
object of nonzero dimension detects the dimensions of all translates. -/
theorem relativeAction_preservesPivot (p : PivotalStructure R) (g : G) :
    letI := relativeAction k γ hf
    letI := relativeTensorAction k γ hf
    PivotalPair.Preserves (CategoricalGroupAction.act R g) p p := by
  let := relativeAction k γ hf
  let := relativeTensorAction k γ hf
  let := relativeTensor k γ
  let := relativeSemisimple k γ fin nz
  let F := CategoricalGroupAction.act R g
  have : F.IsEquivalence :=
    (CategoricalGroupAction.equivalence R g).isEquivalence_functor
  apply (PivotalPair.preserves_iff_scalarDim k p p F).mpr
  intro X _
  obtain ⟨i,hi⟩ := relativeGrading_faithful k γ fin nz hf g
  have hx := (relativeGrading_component k γ fin nz _ _).mp
    ((component_rep_iff k (relativeGrading k γ fin nz) g i).mpr hi)
  have e := p.scalarDim_iso k (Crossing.cross a (X := i.rep) hx X)
  have t := ((p.scalarDim_tensor k i.rep X).symm.trans e).trans
    (p.scalarDim_tensor k ((Crossing.family a g).obj X) i.rep)
  rw [mul_comm (p.scalarDim k i.rep)] at t
  have nz' : p.scalarDim k i.rep ≠ 0 := fun h =>
    leftQuantumTrace_ne_zero_of_semisimple k (relativeCenter_semisimple k γ fin nz)
      (X := i.rep) (p.iso.app i.rep)
      ((map_eq_zero_iff _ (TensorCategory.unitEndEquiv (k := k) (C := R)).symm.injective).mp h)
  exact mul_right_cancel₀ nz' t.symm

end CatLib.SemisimpleGrading
