/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:42:24 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.MoritaParameters
public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence

/-! # Pointedness of the dual as a predicate on module equivalence classes -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

theorem pointed_iff_of_monoidal_equivalence
    {B D : Type*} [Category* B] [Category* D] [MonoidalCategory B] [MonoidalCategory D]
    [Abelian B] [Abelian D] (E : B ≌ D) [E.functor.Monoidal] :
    IsPointedTensorCategory (C := B) ↔ IsPointedTensorCategory (C := D) := by
  let := E.inverseMonoidal
  constructor
  · intro p X _
    exact ((p _ (simple_obj E.inverse X)).map E.functor).of_iso (E.counitIso.app X)
  · intro p X _
    exact ((p _ (simple_obj E.functor X)).map E.inverse).of_iso (E.unitIso.symm.app X)

namespace SemisimpleModuleModel
variable {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]

/-- The dual is computed by any fusion model of the module endofunctors. -/
def HasPointedDual : Classes k C → Prop :=
  Quotient.lift (fun M : SemisimpleModuleModel.{u+1} k C =>
    IsPointedTensorCategory (C := M.partner.carrier)) (by
      rintro M N ⟨E⟩
      let : E.toFunctor.Linear k := ModuleFunctor.linearOfAction k E.toModuleFunctor
      obtain ⟨F,_,⟨mon⟩⟩ := (M.comparison.transport E).equivalentPartner N.comparison
      exact propext (pointed_iff_of_monoidal_equivalence F))

theorem hasPointedDual_iff (M : SemisimpleModuleModel.{u+1} k C)
    {D : Type*} [Category* D] [FusionCategory k D]
    (e : MoritaDualEquivalence (C := C) (D := D) k M.carrier) :
    HasPointedDual (k := k) (C := C) (Quotient.mk _ M) ↔ IsPointedTensorCategory (C := D) := by
  obtain ⟨F,_,⟨mon⟩⟩ := M.comparison.equivalentPartner e
  exact pointed_iff_of_monoidal_equivalence F

end SemisimpleModuleModel
end CatLib
