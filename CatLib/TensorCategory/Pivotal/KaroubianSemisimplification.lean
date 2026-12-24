/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:09:22 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.KaroubianLabels
public import CatLib.TensorCategory.Pivotal.KaroubianIdeal
public import CatLib.TensorCategory.Pivotal.ProjectedUnit
public import CatLib.TensorCategory.Semisimple.FusionConstructors
public import CatLib.CategoryTheory.Abelian.SemisimpleLength

/-! # Karoubian semisimplification

Etingof–Ostrik, Theorem 2.6. The trace quotient of the given Karoubian
category is abelian semisimple with the induced rigid monoidal structure.
Its unit has exactly the original endomorphisms. This gives the tensor
category statement when the base field acts by all unit endomorphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib.PivotalStructure
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [Preadditive C] [HasFiniteBiproducts C] [IsIdempotentComplete C] [Linear k C]
    [hf : ∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
    [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (p : PivotalStructure C) (hn : (p.cyclicTrace k).KillsNilpotents)
    (hd : ∀ A : C, Indecomposable A → (p.leftTrace (𝟙 A) = 0 ↔ p.rightTrace (𝟙 A) = 0))
local notation "T" => p.cyclicTrace k
local notation "Q" => CyclicTrace.Quot (p.cyclicTrace k)

local instance finiteEnd (X : C) : FiniteDimensional k (X ⟶ X) := hf X X

include hn hd in
/-- The projection tensor, linear operations and abelian structure on
the trace quotient satisfy the multitensor axioms. -/
theorem karoubian_isMultitensor :
    letI := p.karoubian_tensorStable k hn hd
    letI := (T).karoubianAbelian hn
    IsMultitensorCategory k Q := by
  let := p.karoubian_tensorStable k hn hd
  let := (T).karoubianAbelian hn
  have localFinite : LocallyFinite k Q := {
    hom_finite := (T).quotient_hom_finite
    finite_length := fun X => ((T).karoubian_semisimple hn X).hasFiniteLength }
  exact { localFinite, (inferInstance : MonoidalLinear k Q) with }

/-- The semisimplification on the actual quotient, including when the
tensor unit admits nontrivial summands. -/
@[instance_reducible] def karoubianSemisimplification : MultitensorCategory k Q := by
  let := p.karoubian_tensorStable k hn hd
  let := (T).karoubianAbelian hn
  let := p.karoubian_isMultitensor k hn hd
  exact MultitensorCategory.ofExisting k Q

/-- Every object of the projected rigid category splits as a finite sum of simples. -/
theorem karoubian_semisimple :
    letI := p.karoubianSemisimplification k hn hd
    ∀ X : Q, IsFiniteSemisimple X :=
  (T).karoubian_semisimple hn

/-- The scalar-unit convention for tensor categories is preserved and reflected. -/
theorem karoubian_isTensor_iff :
    letI := p.karoubianSemisimplification k hn hd
    IsTensorCategory k Q ↔ Function.Bijective (algebraMap k (End (𝟙_ C))) := by
  let := p.karoubianSemisimplification k hn hd
  exact ⟨fun h => (p.project_unit_scalars_iff k).mp h.unit_scalars,
    fun h => { unit_scalars := (p.project_unit_scalars_iff k).mpr h }⟩

/-- The tensor category of Theorem 2.6 with its given action of the scalar field. -/
@[instance_reducible] def karoubianTensorCategory
    (unit : Function.Bijective (algebraMap k (End (𝟙_ C)))) : TensorCategory k Q := by
  let := p.karoubianSemisimplification k hn hd
  let := (p.karoubian_isTensor_iff k hn hd).mpr unit
  exact TensorCategory.ofExisting k Q

/-- Finiteness of surviving classes characterizes fusion in this setting too. -/
theorem karoubian_fusion_iff (unit : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    letI := p.karoubianTensorCategory k hn hd unit
    IsFusionCategory k Q ↔ Finite (T).Label := by
  let := p.karoubianTensorCategory k hn hd unit
  constructor
  · intro h
    let : Finite (SimpleClass Q) := h.toIsMultifusionCategory.toFiniteAbelianCategory.finite_simples
    exact Finite.of_injective _ ((T).karoubianSimpleEquiv hn).injective
  · intro h
    have := Finite.of_surjective _ ((T).karoubianSimpleEquiv hn).surjective
    exact IsFusionCategory.ofSemisimple k Q (p.karoubian_semisimple k hn hd)
      ((p.project_unit_scalars_iff k).mpr unit)

end CatLib.PivotalStructure
