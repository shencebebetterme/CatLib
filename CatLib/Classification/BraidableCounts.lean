/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:21:38 +08:00
-/
module

public import CatLib.Classification.Categorifications

/-! # Restricting to tensor categories which admit a braiding

A catalog covering all braided members of a family suffices to count
its braided and ribbon equivalence classes. No cover is required for
the tensor categories which admit no braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionTable
set_option backward.isDefEq.respectTransparency false

universe u v
namespace FusionModel
variable {V W : FusionModel.{u,v,0} ℂ → Prop}
    (h : ∀ P, BraidedCategory P.carrier → (V P ↔ W P))

/-- Change the family on the nonbraidable part while retaining every braiding. -/
def braidingsCongr : Quotient (braidedRelation V) ≃ Quotient (braidedRelation W) := by
  let f : Braidings V → Braidings W := fun P => ⟨⟨P.1.val,(h _ P.2).mp P.1.property⟩,P.2⟩
  refine quotientEquivOfCover _ _ f (fun _ _ => Iff.rfl) ?_
  rintro ⟨⟨P,p⟩,b⟩
  exact ⟨⟨⟨P,(h P b).mpr p⟩,b⟩,(braidedRelation W).refl _⟩

/-- The same change of family retains every compatible ribbon structure. -/
def ribbonsCongr : Quotient (ribbonRelation V) ≃ Quotient (ribbonRelation W) := by
  let f : Ribbons V → Ribbons W := fun P => ⟨⟨P.1.val,(h _ P.2.1).mp P.1.property⟩,P.2⟩
  refine quotientEquivOfCover _ _ f (fun _ _ => Iff.rfl) ?_
  rintro ⟨⟨P,p⟩,b⟩
  exact ⟨⟨⟨P,(h P b.1).mpr p⟩,b⟩,(ribbonRelation W).refl _⟩

include h in
theorem braided_counts_congr : (counts V).2 = (counts W).2 :=
  Prod.ext (Nat.card_congr (braidingsCongr h)) (Nat.card_congr (ribbonsCongr h))

end FusionModel

/-- Sum both counts over a separated set of rows with braided coverage. -/
theorem FusionTable.Entry.braided_counts_eq_sum {ι : Type*} [Fintype ι] (rows : ι → Entry)
    (s : Entry.Separated rows) {V : FusionModel.{u,v,0} ℂ → Prop}
    (h : ∀ P, BraidedCategory P.carrier → (V P ↔ Entry.Supported rows P)) :
    (FusionModel.counts V).2 = ∑ i, (rows i).counts.2 := by
  rw [FusionModel.braided_counts_congr h,Entry.counts_eq_sum rows s (fun _ => Iff.rfl),
    Prod.snd_sum]

end CatLib
