/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:34:28 +08:00
-/
module

public import CatLib.FusionCategory.Grading.Adjoint

/-! # Identifying the adjoint category by the constituents of simple squares -/

@[expose] public section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

/-- If a fusion subcategory consists exactly of the constituents of the
products of simples with their duals, it is the adjoint category. -/
theorem adjoint_of_squares (S : ClosedSimpleClasses k C)
    (squares : ∀ l, S.mem l ↔ ∃ i : SimpleClass C,
      fusionMultiplicity k i.rep (fusionDualClass k i).rep l.rep ≠ 0) :
    S.property = adjointSubcategory (⊤ : ObjectProperty C) := by
  classical
  let := SimpleClass.fintype k C
  have t : simpleSupport (Set.univ : Set (SimpleClass C)) = ⊤ :=
    funext fun _ => propext ⟨fun _ => trivial,fun _ _ _ => Set.mem_univ _⟩
  rw [← t,adjointSubcategory_support k]
  have pair (i l : SimpleClass C) :
      (fusionBasedRingData (C := C) k).coeff i (fusionDualClass k i) l ≠ 0 ↔
        fusionMultiplicity k i.rep (fusionDualClass k i).rep l.rep ≠ 0 := by
    change (fusionClassBasis k).repr
      (fusionClassBasis k i * fusionClassBasis k (fusionDualClass k i)) l ≠ 0 ↔ _
    rw [fusionClassBasis_mul_coeff,Nat.cast_ne_zero]
  funext X
  refine propext ⟨?_,?_⟩
  · intro h l hl
    obtain ⟨i,hi⟩ := (squares l).mp (h l hl)
    exact .of_mem ⟨i,Set.mem_univ _,(pair i l).mpr hi⟩
  · intro h l hl
    apply (S.simple_rep l).mp
    apply S.isTensor.of_generated k _ (h l hl)
    rintro j ⟨i,_,hi⟩
    exact (S.simple_rep j).mpr ((squares j).mpr ⟨i,(pair i j).mp hi⟩)

end CatLib.ClosedSimpleClasses
