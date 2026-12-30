/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:27:26 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.PointedRank
public import CatLib.TensorCategory.Ribbon.UniquePivot

/-! # Braiding reversal and the forgetful map for ribbon choices

These results concern the actual structures on a fixed tensor category,
before quotienting by autoequivalences.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- When reversal is free and transitive on a nonempty space of braidings,
there are exactly two choices. -/
theorem card_braidings_of_reverse (exists_b : Nonempty (BraidedCategory C))
    (distinct : ∀ b : BraidedCategory C, b ≠ @reverseBraiding C _ _ b)
    (cases : ∀ b c : BraidedCategory C, c = b ∨ c = @reverseBraiding C _ _ b) :
    Nat.card (BraidedCategory C) = 2 := by
  obtain ⟨b⟩ := exists_b
  refine Nat.card_eq_two_iff.mpr ⟨b,@reverseBraiding C _ _ b,distinct b,?_⟩
  exact Set.eq_univ_of_forall fun c => by simpa using cases b c

namespace RibbonChoices
variable [RigidCategory C]
    (unique : ∀ b : BraidedCategory C, letI := b; Nonempty (Unique (RibbonStructure C)))

/-- Forgetting a unique twist is an equivalence, even if there is no braiding. -/
def forgetEquiv : RibbonChoices C ≃ BraidedCategory C :=
  letI : ∀ b : BraidedCategory C, letI := b; Unique (RibbonStructure C) :=
    fun b => (unique b).some
  Equiv.sigmaUnique _ _

@[simp] theorem forgetEquiv_apply (t : RibbonChoices C) : forgetEquiv unique t = t.1 := rfl

include unique in
theorem card_eq_braidings : Nat.card (RibbonChoices C) = Nat.card (BraidedCategory C) :=
  Nat.card_congr (forgetEquiv unique)

/-- When the pivot is unique, existence of a ribbon lift for each braiding
suffices to invert the forgetful map on actual structures. -/
def forgetEquivOfUniquePivot
    (lift : ∀ b : BraidedCategory C, letI := b; Nonempty (RibbonStructure C))
    (pivot : Subsingleton (PivotalStructure C)) :
    RibbonChoices C ≃ BraidedCategory C :=
  letI := pivot
  forgetEquiv fun b =>
    letI := b
    ⟨@uniqueOfSubsingleton _ (RibbonStructure.subsingleton_of_unique_pivot C) (lift b).some⟩

end RibbonChoices
end CatLib
