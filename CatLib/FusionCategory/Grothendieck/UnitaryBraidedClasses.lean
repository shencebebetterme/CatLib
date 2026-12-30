/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:57:50 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.BraidedDimension
public import CatLib.FusionCategory.Grothendieck.UnitaryMarkedTransport

/-! # Unitary braided classes as a global dimension fiber -/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable.UnitaryBraidedRealization
open CategoryTheory TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
universe u v
variable {n : ℕ} {t : FusionTable n} {a d} (h : t.Laws a d)

/-- The original braiding can always be retained on a unitary realization,
including after changing the object and morphism universes. -/
theorem of_model (P : BraidedRealization ℂ h)
    (V : GradedHilbert.UnitaryModel P.C) :
    ∃ Q : UnitaryBraidedRealization.{u,v} h, IsBraidedEquivalent ℂ Q.C P.C := by
  obtain ⟨Q,E,_⟩ := BraidedRealization.marked_unitary.{u,v} P V
  exact ⟨Q,(isBraidedEquivalent_iff_nonempty ℂ Q.C P.C).mpr ⟨E⟩⟩

def forget : Quotient (braidedSetoid.{u,v} h) → Quotient (BraidedRealization.braidedSetoid ℂ h) :=
  Quotient.map toBraidedRealization fun _ _ r => r

theorem forget_injective : Function.Injective (forget.{u,v} h) := by
  intro x y
  obtain ⟨P,rfl⟩ := Quotient.exists_rep x
  obtain ⟨Q,rfl⟩ := Quotient.exists_rep y
  exact fun e => Quotient.sound (Quotient.exact e :
    (BraidedRealization.braidedSetoid ℂ h).r P.toBraidedRealization Q.toBraidedRealization)

theorem mem_range_iff (P : BraidedRealization.{u,v} ℂ h) :
    Quotient.mk _ P ∈ Set.range (forget h) ↔ Nonempty (GradedHilbert.UnitaryModel P.C) := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨Q,rfl⟩ := Quotient.exists_rep x
    exact GradedHilbert.UnitaryModel.of_tensor_equivalence (E := Q.C)
      ((BraidedRealization.braidedSetoid_iff Q.toBraidedRealization P).mp
        (Quotient.exact hx)).isTensorEquivalent
  · rintro ⟨V⟩
    obtain ⟨Q,e⟩ := of_model.{u,v} h P V
    exact ⟨Quotient.mk _ Q,Quotient.sound
      ((BraidedRealization.braidedSetoid_iff Q.toBraidedRealization P).mpr e)⟩

def unitaryBraidedCount := Nat.card (Quotient (braidedSetoid.{1,0} h))

/-- Whenever pseudo-unitarity suffices on the braidable tensor
categories, forgetting the dagger identifies the genuinely unitary braided
classes with the Perron fiber of all braided classes. -/
def perronEquiv (p : ∀ P : BraidedRealization.{u,v} ℂ h,
    IsPseudoUnitary P.C → Nonempty (GradedHilbert.UnitaryModel P.C)) :
    Quotient (braidedSetoid.{u,v} h) ≃ BraidedRealization.DimensionFiber h (t.globalFPDim : ℂ) := by
  refine quotientFiberEquiv _ _ _ toBraidedRealization
    (fun P => P.toRealization.pseudoUnitary_iff.mp (Unitary.pseudoUnitary P.C)) ?_
  intro P eq
  obtain ⟨Q,e⟩ := of_model.{u,v} h P
    (p P (P.toRealization.pseudoUnitary_iff.mpr eq)).some
  exact ⟨Q,(BraidedRealization.braidedSetoid_iff Q.toBraidedRealization P).mpr e⟩

theorem unitaryBraidedCount_eq (p : ∀ P : BraidedRealization.{1,0} ℂ h,
    IsPseudoUnitary P.C → Nonempty (GradedHilbert.UnitaryModel P.C)) :
    unitaryBraidedCount h = BraidedRealization.pseudoUnitaryCount h :=
  Nat.card_congr (perronEquiv h p)

end CatLib.FusionTable.UnitaryBraidedRealization
