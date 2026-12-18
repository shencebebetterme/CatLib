/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:56:18 +08:00
-/
module

public import CatLib.FusionCategory.Braid.NeutralCenter
public import CatLib.FusionCategory.Grading.NeutralDescentDimension
public import CatLib.FusionCategory.Witt.IntegralLagrangian

/-! # A self-centralizing subcategory from a neutral central object -/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open FusionCenter
attribute [local instance] neutralFusionCategory centerRigid FusionCategory.center
set_option maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C] [Fintype (SimpleClass C)]
    (γ : FusionGrading k C G)
local notation "E" => γ.neutralCarriers.FullSubcategory
local notation "B" => γ.Component 1
local notation "H" => γ.neutralRestriction

/-- A version of Green–Nikshych 6.3 for centers. A single neutral object
whose restriction generates a self-centralizing subcategory is enough.
We adjoin all the representations of the grading group before taking
the centralizer. -/
theorem groupTheoretical_of_neutral (int : IsIntegralFusion (C := C) k) (Z : E)
    (sym : Centralizes ((H).obj Z) ((H).obj Z))
    (test : ∀ X Y : Center B, Centralizes X ((H).obj Z) →
      Centralizes Y ((H).obj Z) → Centralizes X Y) :
    IsGroupTheoreticalFusion k C := by
  let := BraidedFusionCategory.ofExisting k (Center C)
  let := SimpleClass.fintype k (Center C)
  let : γ.neutralRestriction.Faithful := {
    map_injective eq := γ.neutralCarriers.hom_ext (Center.ext _ _ (congrArg (fun t => t.f.hom) eq)) }
  have lift (X Y : E) : Centralizes ((H).obj X) ((H).obj Y) ↔ Centralizes X.obj Y.obj :=
    (centralizes_map_iff (H) X Y).trans (centralizes_map_iff γ.neutralCarriers.ι X Y).symm
  let P : ObjectProperty (Center C) := fun W => W = Z.obj ∨ γ.representationImage W
  let K := centralizerClasses k P
  have mem (X : Center C) : K.property X ↔ Centralizes X Z.obj ∧ γ.neutralCarriers X := by
    change (centralizerClasses k P).property X ↔ _
    rw [centralizerClasses_property,← congrFun γ.centralizerClasses_representationImage X,
      centralizerClasses_property]
    exact ⟨fun a => ⟨a _ (.inl rfl),fun W h => a W (.inr h)⟩,
      fun ⟨c,h⟩ W hw => hw.elim (fun e => e ▸ c) (h W)⟩
  have inc : P ≤ K.property := by
    rintro W (rfl|⟨V,rfl⟩)
    · exact (mem _).mpr ⟨(lift Z Z).mp sym,Z.property⟩
    · exact (mem _).mpr ⟨γ.centralizes_of_neutral Z.obj Z.property V,
        (γ.neutralRepresentation.obj V).property⟩
  apply groupTheoretical_of_selfCentralizing_subcategory k K _ int
  apply le_antisymm
  · apply (ClosedSimpleClasses.property_le_iff ..).mp
    intro X hx
    rw [ClosedSimpleClasses.centralizer,centralizerClasses_property]
    intro Y hy
    obtain ⟨cx,nx⟩ := (mem X).mp hx
    obtain ⟨cy,ny⟩ := (mem Y).mp hy
    exact (lift ⟨X,nx⟩ ⟨Y,ny⟩).mp (test _ _ ((lift ⟨X,nx⟩ Z).mpr cx)
      ((lift ⟨Y,ny⟩ Z).mpr cy))
  · exact fun _ h X hx => h X (inc X hx)

end CatLib.FusionGrading
