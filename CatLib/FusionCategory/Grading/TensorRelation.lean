/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen, shence
Created: 2026-12-30 11:15:14 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.FusionDuality
public import CatLib.CategoryTheory.Semisimple.SupportedObjects

/-! # Simple constituents under tensor products and tensor functors

A tensor relation records the possible target constituents of each simple.
Its image sends an object property to the subcategory supported on those
constituents. It needs no nilpotence or tower assumptions.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 500000

section
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)]

/-- A nonzero structure coefficient detects an actual simple subobject. -/
theorem fusion_coeff_ne_zero_iff (i j l : SimpleClass C) :
    (fusionBasedRingData (C := C) k).coeff i j l ≠ 0 ↔ ∃ f : l.rep ⟶ i.rep ⊗ j.rep, f ≠ 0 := by
  change (fusionClassBasis k).repr (fusionClassBasis k i * fusionClassBasis k j) l ≠ 0 ↔ _
  rw [fusionClassBasis_mul_coeff, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero]
  exact Module.finrank_pos_iff_exists_ne_zero

end

/-- The relation “j occurs in the image of i”, allowing restriction to a
diagonal block of the target. The last axiom only asserts that each
constituent lifts to *some* constituent of the source product. -/
structure TensorRelation (k : Type*) [Field k] [IsAlgClosed k] (C D : Type*)
    [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D] where
  occurs : SimpleClass C → SimpleClass D → Prop
  unit : occurs (fusionUnitClass k) (fusionUnitClass k)
  dual {i x} : occurs i x → occurs (fusionDualClass k i) (fusionDualClass k x)
  mul {i j x y z} : occurs i x → occurs j y → (∃ f : z.rep ⟶ x.rep ⊗ y.rep, f ≠ 0) →
    ∃ l, occurs l z ∧ ∃ f : l.rep ⟶ i.rep ⊗ j.rep, f ≠ 0

/-- For a relation obtained by taking simple constituents of a tensor
functor, the source unit has only one possible target label. -/
structure TensorConstituents (k : Type*) [Field k] [IsAlgClosed k] (C D : Type*)
    [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
    extends TensorRelation k C D where
  from_unit {x} : occurs (fusionUnitClass k) x → x = fusionUnitClass k

namespace TensorRelation
variable {k C D : Type*} [Field k] [IsAlgClosed k] [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] (R : TensorRelation k C D)

/-- The subcategory supported on all constituents coming from P. -/
def image (P : ObjectProperty C) : ObjectProperty D :=
  simpleSupport {j | ∃ i : SimpleClass C, P i.rep ∧ R.occurs i j}

theorem image_rep (P : ObjectProperty C) (j : SimpleClass D) :
    R.image P j.rep ↔ ∃ i : SimpleClass C, P i.rep ∧ R.occurs i j :=
  simpleSupport.rep_iff _ j

theorem image_mono : Monotone R.image := by
  rintro P Q le X h j f
  obtain ⟨i,hi,r⟩ := h j f
  exact ⟨i,le _ hi,r⟩

theorem image_top (surj : ∀ j, ∃ i, R.occurs i j) :
    R.image ⊤ = ⊤ := by
  apply top_unique
  intro X _ j _
  obtain ⟨i,r⟩ := surj j
  exact ⟨i,trivial,r⟩

end TensorRelation
end CatLib
