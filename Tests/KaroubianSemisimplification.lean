/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:11:39 +08:00
-/
import papers.P2019_Etingof_Ostrik_Semisimplification.Main

/-! # Karoubian semisimplification from the two assumptions of Theorem 2.6 -/

open CatLib CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] [IsIdempotentComplete C] [Linear k C]
    [fin : ∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [MonoidalCategory C] [RigidCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (p : PivotalStructure C)
    (hn : ∀ ⦃X : C⦄ (f : End X), IsNilpotent f → p.leftTrace f.asHom = 0)
    (hd : ∀ A : C, Indecomposable A → (p.leftTrace (𝟙 A) = 0 ↔ p.rightTrace (𝟙 A) = 0))

local instance finiteEnd (X : C) : FiniteDimensional k (X ⟶ X) := fin X X
local notation "T" => p.cyclicTrace k
local notation "Q" => CyclicTrace.Quot (p.cyclicTrace k)

include hn hd in
example : TensorStable (T).relation := p.karoubian_tensorStable k hn hd

example :
    letI := p.karoubianSemisimplification k hn hd
    ∀ X : Q, IsFiniteSemisimple X := p.karoubian_semisimple k hn hd

include hn in
example : Nonempty ((T).Label ≃ SimpleClass Q) := ⟨(T).karoubianSimpleEquiv hn⟩

include hn in
example (A : Q) : Simple A ↔
    ∃ X : C, Indecomposable X ∧ p.leftTrace (𝟙 X) ≠ 0 ∧ Nonempty ((T).project.obj X ≅ A) :=
  (T).simple_iff_project hn A

example :
    letI := p.karoubianSemisimplification k hn hd
    IsTensorCategory k Q ↔ Function.Bijective (algebraMap k (End (𝟙_ C))) :=
  p.karoubian_isTensor_iff k hn hd

example (u : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    letI := p.karoubianTensorCategory k hn hd u
    IsFusionCategory k Q ↔ Finite (T).Label := p.karoubian_fusion_iff k hn hd u

example [BraidedCategory C] :
    letI := p.karoubian_tensorStable k hn hd
    (T).project.Braided := by
  let := p.karoubian_tensorStable k hn hd
  infer_instance

example [SymmetricCategory C] :
    letI := p.karoubian_tensorStable k hn hd
    Nonempty (SymmetricCategory Q) := by
  let := p.karoubian_tensorStable k hn hd
  exact ⟨inferInstance⟩

#print axioms indecomposable_resolution
#print axioms indecomposable_image_lift
#print axioms CyclicTrace.KillsNilpotents
#print axioms CyclicTrace.trace_noniso_karoubian
#print axioms CyclicTrace.trace_scalar_karoubian
#print axioms CyclicTrace.mem_radical_karoubian
#print axioms CyclicTrace.radical_entries
#print axioms CyclicTrace.radical_eq_of_dimensions
#print axioms PivotalStructure.rightCyclicTrace
#print axioms PivotalStructure.right_killsNilpotents
#print axioms PivotalStructure.mem_rightRadical_iff
#print axioms PivotalStructure.tensor_rightRadical
#print axioms PivotalStructure.tensorStable_of_radical_eq
#print axioms PivotalStructure.karoubian_radical_eq
#print axioms PivotalStructure.karoubian_tensorStable
#print axioms CyclicTrace.quotient_idempotentComplete
#print axioms CyclicTrace.quotient_schur
#print axioms CyclicTrace.karoubianAbelian
#print axioms CyclicTrace.karoubian_semisimple
#print axioms CyclicTrace.isZero_project_karoubian
#print axioms CyclicTrace.simple_project_karoubian
#print axioms CyclicTrace.simple_iff_project
#print axioms CyclicTrace.project_iso_karoubian
#print axioms CyclicTrace.karoubianSimpleEquiv
#print axioms CyclicTrace.karoubianSimpleRepIso
#print axioms PivotalStructure.project_unit_bijective
#print axioms PivotalStructure.project_unit_scalars_iff
#print axioms PivotalStructure.karoubian_isMultitensor
#print axioms PivotalStructure.karoubianSemisimplification
#print axioms PivotalStructure.karoubian_semisimple
#print axioms PivotalStructure.karoubian_isTensor_iff
#print axioms PivotalStructure.karoubianTensorCategory
#print axioms PivotalStructure.karoubian_fusion_iff
#print axioms TensorStable.quotientBraided
#print axioms TensorStable.projectBraided
#print axioms TensorStable.quotientSymmetric
