/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Semisimple.Criteria
public import CatLib.TensorCategory.Center.Semisimple.Ribbon
public import CatLib.TensorCategory.Center.Semisimple.Finiteness
public import CatLib.TensorCategory.Center.Semisimple.Induction.Trace
public import CatLib.TwoCategory.StateSum.FusionCategory

@[expose] public section
attribute [local instance] CatLib.FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false
open CatLib
/-!
# The centre of a spherical fusion category

Over an algebraically closed field every object of a spherical fusion category has an induced
object in the centre, weighted by the dimensions of the simple objects, and the dimension of an
object of the centre is that of the underlying object.
-/

open CategoryTheory MonoidalCategory Limits Module

namespace CatLib.FusionCategory

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalStructure C] [IsFusionCategory k C]

variable [TraceSpherical C]

omit [IsAlgClosed k] in
/-- The right trace of the inverse pivotal isomorphism is the dimension. -/
theorem rightQuantumTrace_pivotalIso_inv (X : C) :
    inverseQuantumTrace (ChosenPivotal.pivotalIso X).inv = qdim k X • 𝟙 (𝟙_ C) := by
  rw [← rightCatTrace_id_eq_qdim, ChosenPivotal.rightTrace_formula, Category.comp_id]

namespace Center
open CategoryTheory.Center

/-- Every object of a spherical fusion category has an induced object in the centre. -/
theorem exists_isInduced_rep [Fintype (SimpleClass C)] :
    ∃ (u : SimpleClass C) (e : u.rep ≅ 𝟙_ C), qdim k u.rep = 1 ∧ ∀ X : C, ∃ Y i p,
      IsInduced (haveI := IsMultifusionCategory.schur k (C := C)
        isSplittingFamily_simpleRep k) e (fun j => ChosenPivotal.pivotalIso j.rep)
        (fun j : SimpleClass C => qdim k j.rep) X Y i p := by
  have := IsMultifusionCategory.schur k (C := C)
  have := RingCategory.simpleUnit k (C := C)
  obtain ⟨e⟩ := SimpleClass.rep_iso (𝟙_ C)
  have hu : qdim k (SimpleClass.of (𝟙_ C)).rep = 1 := by
    rw [qdim, catDim_congr e, catDim_unit, HasScalarEnd.map_id]
  refine ⟨_, e, hu, fun X => ?_⟩
  have := CategoryTheory.Abelian.hasFiniteBiproducts (C := C)
  exact exists_isInduced (isSplittingFamily_simpleRep k) e
    (fun h => (zero_ne_one : (0 : k) ≠ 1)
      ((HasScalarEnd.bijective_smul_id (X := 𝟙_ C)).1 (by simp [h])))
    (fun j => rightQuantumTrace_pivotalIso_inv j.rep) (fun j => qdim_simple_ne_zero j.rep)
    (by rw [hu, one_smul]; exact (catDim_congr e).trans catDim_unit) X

omit [IsAlgClosed k] [TraceSpherical C] in
/-- An object of the centre has the dimension of its underlying object. -/
theorem qdim_center [IsFusionCategory k (Center C)] (X : Center C) :
    qdim k X = qdim k X.1 := by
  refine (HasScalarEnd.endScalar_eq_iff.2 (Center.Hom.ext ?_))
  change ChosenPivotal.dim _ = _
  exact (HasScalarEnd.smul_id _).symm

end Center

end CatLib.FusionCategory
