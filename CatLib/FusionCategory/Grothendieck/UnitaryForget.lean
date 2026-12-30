/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:38:00 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.UnitaryClasses

/-! # Forgetting unitary structures when every tensor class is unitarizable

The unitary equivalence relation on the source and the tensor relation
on the target have the same classes. This comparison works in each
choice of object and morphism universes.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory TensorCategory

/-- A unitary representative tests the original tensor class by actual
unitary monoidal equivalences. -/
theorem GradedHilbert.UnitaryModel.unitaryEquivalence_iff {C D : Type*}
    [Category* C] [Category* D] [UnitaryFusionCategory C] [FusionCategory ℂ D]
    (U : GradedHilbert.UnitaryModel D) :
    (∃ (F : C ⥤ U.Category) (_ : F.Monoidal), IsUnitaryMonoidalEquivalence F) ↔
      IsTensorEquivalent ℂ C D :=
  isTensorEquivalent_iff_unitary.symm.trans
    ⟨fun e => e.trans U.tensorEquivalent, fun e => e.trans U.tensorEquivalent.symm⟩

namespace FusionTable.UnitaryRealization
open GradedHilbert
universe u v
variable {n : ℕ} {t : FusionTable n} {a d} (h : t.Laws a d)

/-- The canonical comparison when the forgetful map hits every class. -/
def forgetEquiv (all : ∀ P : Realization.{u,v} ℂ h, Nonempty (UnitaryModel P.C)) :
    Quotient (tensorSetoid.{u,v} h) ≃ Quotient (Realization.tensorSetoid.{u,v} ℂ h) := by
  refine Equiv.ofBijective (forget h) ⟨forget_injective h, ?_⟩
  intro q
  obtain ⟨P, rfl⟩ := Quotient.exists_rep q
  exact (mem_range_iff h P).mpr (all P)

theorem unitaryTensorCount_eq_of_all
    (all : ∀ P : Realization.{1,0} ℂ h, Nonempty (UnitaryModel P.C)) :
    unitaryTensorCount h = Nat.card (Quotient (Realization.tensorSetoid.{1,0} ℂ h)) :=
  Nat.card_congr (forgetEquiv h all)

end FusionTable.UnitaryRealization
end CatLib
