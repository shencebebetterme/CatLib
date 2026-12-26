/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.SphericalDimNeZero.
-/
module
public import CatLib.TensorCategory.PivotalTwistBalanced.Properties
public import CatLib.TensorCategory.SphericalDimNeZero
public import CatLib.TensorCategory.Semisimple.Spherical.Properties

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open CatLib
/-! # The dimension of a spherical fusion category in characteristic zero -/

open CatLib.ChosenPivotal (pivotalIso pivotalIso_naturality)

universe w v u

open CategoryTheory MonoidalCategory

namespace CatLib.TensorCategory

section Trace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalStructure C]

/-- The quantum trace of the dual `Xᘁ ⟶ Xᘁᘁᘁ` of the inverse of the pivotal isomorphism
`X ≅ Xᘁᘁ` is the left trace of `𝟙 X`. -/
theorem quantumTrace_rightAdjointMate_pivotalIso_inv (X : C) :
    quantumTraceToDoubleDual ((ChosenPivotal.pivotalIso X).invᘁ) = ChosenPivotal.rightTrace (𝟙 X) := by
  simp only [quantumTraceToDoubleDual, ChosenPivotal.rightTrace_formula, leftQuantumTrace, inverseQuantumTrace]
  rw [rightAdjointMate_comp_evaluation, Category.comp_id]

end Trace

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalStructure C]
  [AdmitsFusion k C]

/-- In a pivotal fusion category over an algebraically closed field of characteristic zero, the
sum over the classes of simple objects of the product of the right and the left dimension of a
representative is not zero. -/
theorem sum_endScalar_rightTrace_mul_leftTrace_ne_zero [Fintype (SimpleClass C)] :
    ∑ a : SimpleClass C, endScalar k (ChosenPivotal.leftTrace (𝟙 a.rep)) *
      endScalar k (ChosenPivotal.rightTrace (𝟙 a.rep)) ≠ 0 := by
  have key := sum_endScalar_quantumTrace_mul_ne_zero k
    fun a : SimpleClass C => ChosenPivotal.pivotalIso a.rep
  simp only [quantumTrace_pivotalIso_hom, quantumTrace_rightAdjointMate_pivotalIso_inv] at key
  exact key

end Fusion

end CatLib.TensorCategory

namespace CatLib.ChosenPivotal
open CategoryTheory MonoidalCategory

open CatLib.TensorCategory

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalStructure C]
  [TraceSpherical C] [AdmitsFusion k C]

/-- **Nonvanishing of the dimension of a spherical fusion category.** Over an algebraically
closed field of characteristic zero, the sum of the squares of the dimensions of the simple
objects of a spherical fusion category, one from each isomorphism class, is not zero. -/
theorem categoryDim_out_ne_zero :
    categoryDim k (fun a : SimpleClass C => a.rep) ≠ 0 := by
  classical
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have key := sum_endScalar_rightTrace_mul_leftTrace_ne_zero k (C := C)
  unfold categoryDim
  rw [finsum_eq_sum_of_fintype]
  convert key using 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [scalarRightDim, rightDim, ChosenPivotal.trace_eq, sq]

end CatLib.ChosenPivotal

namespace CatLib.TensorCategory

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [PivotalStructure C] [TraceSpherical C] [AdmitsFusion k C]

/-- **Nonvanishing of the dimension of a braided spherical fusion category.** Over a
field of characteristic zero that is algebraically closed, the dimension `∑ d(X)²` of a braided
spherical fusion category, computed with the twist of the spherical structure, is not zero. -/
theorem premodularDim_pivotalTwist_ne_zero : premodularDim k (pivotalTwist C
    pivotalIso pivotalIso_naturality) ≠ 0 := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  classical
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have key := sum_endScalar_rightTrace_mul_leftTrace_ne_zero k (C := C)
  have hC : IsPremodular k (pivotalTwist C pivotalIso pivotalIso_naturality) :=
    ⟨inferInstance, isRibbon_pivotalTwist_of_isTwist k (isTwist_pivotalTwist C) fun X _ =>
      exists_eq_smul_id_of_surjective_algebraMap
        (AdmitsLocallyFinite.bijective_algebraMap_end k X).2⟩
  rw [premodularDim, ite_eq_left hC, premodularDimAux, finsum_eq_sum_of_fintype]
  convert key using 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ribbonScalarDim, ribbonDim_pivotalTwist, ← ChosenPivotal.trace_eq, sq]

/-- A braided spherical fusion category over an algebraically closed field of characteristic
zero whose Müger centre is trivial is modular, for the twist of the spherical structure. -/
theorem isModular_pivotalTwist_of_hasTrivialMugerCenter (h : HasTrivialMugerCenter C) :
    IsModular k (pivotalTwist C pivotalIso pivotalIso_naturality) := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  have hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)) := fun X _ =>
    AdmitsLocallyFinite.bijective_algebraMap_end k X
  have hC : IsPremodular k (pivotalTwist C pivotalIso pivotalIso_naturality) :=
    ⟨inferInstance, isRibbon_pivotalTwist_of_isTwist k (isTwist_pivotalTwist C) fun X hX =>
      exists_eq_smul_id_of_surjective_algebraMap (hsplit X hX).2⟩
  exact (isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k (pivotalTwist C
    pivotalIso pivotalIso_naturality) hC
    hsplit).mpr ⟨premodularDim_pivotalTwist_ne_zero k, h⟩

end CatLib.TensorCategory
