/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:39:17 +08:00
-/
module

public import CatLib.FusionCategory.Grading.RelativeInduction

/-!
# The grading of the relative center in arbitrary rank

The neutral simple classes form a finite tensor subcategory. Induction
from this subcategory preserves each degree, and hence forces the carrier
of each simple relative central object to be homogeneous. No finiteness
of the grading group or of the ambient rank is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.SemisimpleGrading
open CategoryTheory MonoidalCategory GrothendieckRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable (k : Type*) [Field k] [IsAlgClosed k] {C G : Type*} [Group G] [Category* C]
    [TensorCategory k C] [SemisimpleMultitensorCategory k C] (γ : SemisimpleGrading k C G)
local notation "ss" => SemisimpleMultitensorCategory.semisimple (k := k) (C := C)
local notation "P" => component k γ 1
local notation "N" => ObjectProperty.FullSubcategory P
local notation "B" => semisimpleBasedRingData k ss

/-- The kernel of the lift out of the universal grading gives the neutral
tensor subcategory, without assuming any bound on the total rank. -/
theorem neutralTensor : IsTensorSubcategory P := by
  let f := γ.lift (B).toPositiveBasis
  let S := (B).supportOfSubgroup (semisimpleBasedRingData_isUnital k ss) f.ker
  have e : {i | γ.degree i = 1} = S.val := by
    ext i
    change γ.degree i = 1 ↔ γ.lift (B).toPositiveBasis ((B).universalGrading.degree i) = 1
    rw [PositiveBasis.Grading.lift_degree]
  exact simpleSupport.isTensor_of_isClosedSupport k ss (e.symm ▸ S.property.1)

theorem neutralMonoidal : (P).IsMonoidal := (neutralTensor k γ).isMonoidal
attribute [local instance] neutralMonoidal

local notation "R" => RelativeCenter (ObjectProperty.ι P)
local notation "U" => RelativeCenter.forget (ObjectProperty.ι P)
local notation "t" => neutralTensor k γ

variable (fin : ∀ g : G, Set.Finite {i : SimpleClass C | γ.degree i = g})

include fin in
omit [IsAlgClosed k] [SemisimpleMultitensorCategory k C] in
theorem finite_neutral : Set.Finite {i : SimpleClass C | P i.rep} :=
  (fin 1).subset fun i h => (component_rep_iff k γ 1 i).mp h

/-- The tensor structure of the whole graded center. -/
@[instance_reducible] def relativeTensor : TensorCategory k R :=
  letI := (t).rigidCategory
  RelativeCenter.tensor k

local instance relativeRigid : RigidCategory R :=
  letI := (t).rigidCategory
  inferInstance

local instance relativeIsTensor : IsTensorCategory k R :=
  (relativeTensor k γ).toIsTensorCategory

include fin in
/-- Simplicity in the relative center forces a unique homogeneous degree
on the underlying object, without any invertibility assumption. -/
theorem relativeSimple_degree (j : SimpleClass R) :
    ∃! g, component k γ g j.rep.1 := by
  obtain ⟨_,I,⟨a⟩,hi⟩ := (t).relativeCenter_induction ss k (finite_neutral k γ fin)
  obtain ⟨i,occ,f,hf⟩ := IsTensorSubcategory.relativeCenter_occurs a j (ss _)
  refine ⟨γ.degree i, ?_, fun _ h => (h i occ).symm⟩
  let := mono_of_nonzero_from_simple hf
  apply (simpleSupport {r : SimpleClass C | γ.degree r = γ.degree i}).prop_of_mono ((U).map f)
  apply hi
  intro T
  simpa only [one_mul,mul_one,component] using component_tensor k ss γ
    (component_tensor k ss γ T.property ((component_rep_iff k γ _ i).mpr rfl))
    ((t).dual T.property).2

variable (nz : letI := (neutralTensor k γ).rigidCategory
               TensorCategory.globalDim k (component k γ 1).FullSubcategory ≠ 0)

include fin nz in
theorem relativeCenter_semisimple : ∀ X : R, IsFiniteSemisimple X :=
  (t).relativeCenter_semisimple ss k (finite_neutral k γ fin) nz


local notation "sr" => relativeCenter_semisimple k γ fin nz

/-- The degree map on the graded center, with the tensor rule on the actual
composition basis of its Grothendieck ring. -/
def relativeGrading : SemisimpleGrading k R G where
  degree j := (relativeSimple_degree k γ fin j).choose
  mul_degree i j l h := by
    obtain ⟨f,hf⟩ := (composition_coeff_ne_zero_iff k sr i j l).mp h
    let := mono_of_nonzero_from_simple hf
    symm
    apply (relativeSimple_degree k γ fin l).choose_spec.2
    unfold component
    apply (simpleSupport _).prop_of_mono ((U).map f)
    exact component_tensor k ss γ (relativeSimple_degree k γ fin i).choose_spec.1
      (relativeSimple_degree k γ fin j).choose_spec.1

include fin nz
local notation "δ" => relativeGrading k γ fin nz

/-- Homogeneity is detected and reflected on the carrier. -/
theorem relativeGrading_component (g : G) (X : R) :
    component k δ g X ↔ component k γ g X.1 := by
  let S := {j | (δ).degree j = g}
  let T := {i | γ.degree i = g}
  have e := (Semisimple.map_supportProjector_iff sr S ss T (U)).mpr
    (fun i j hj => iff_of_eq
      (congrArg (· = g) ((relativeSimple_degree k γ fin i).choose_spec.1 j hj).symm)) X
  change simpleSupport S X ↔ simpleSupport T ((U).obj X)
  rw [← Semisimple.supportProjector_eq_id_iff sr S,
    ← Semisimple.supportProjector_eq_id_iff ss T, e, ← (U).map_id]
  exact (U).map_injective.eq_iff.symm

/-- Dominance preserves faithfulness, also for infinite groups. -/
theorem relativeGrading_faithful (hf : γ.IsFaithful) : (δ).IsFaithful := by
  intro g
  obtain ⟨i,rfl⟩ := hf g
  obtain ⟨j,f,hf⟩ := IsDominant.exists_simple_map_of_semisimple sr ss (U)
    ((t).relativeCenter_induction ss k (finite_neutral k γ fin)).1 i.rep
  exact ⟨j, ((relativeSimple_degree k γ fin j).choose_spec.1 i ⟨f,hf⟩).symm⟩

/-- Every homogeneous component has finitely many simple classes. -/
theorem relativeGrading_finite (g : G) :
    Set.Finite {i : SimpleClass R | (δ).degree i = g} :=
  ((t).relativeCenter_finite_over ss k (finite_neutral k γ fin) (fin g)).subset
    (fun i hi => (relativeGrading_component k γ fin nz _ _).mp
      ((component_rep_iff k δ g i).mpr hi))

end CatLib.SemisimpleGrading
