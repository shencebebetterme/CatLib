/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:42:21 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.PseudoUnitaryClasses
public import CatLib.FusionCategory.Grothendieck.ForgetRealization

/-! # Pseudo-unitary fibers of braided equivalence classes -/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable.BraidedRealization
universe u v w
variable {k : Type w} [Field k] [IsAlgClosed k] {n : ℕ} {t : FusionTable n}
    {unit dual} {h : t.Laws unit dual}

def classDimension : Quotient (braidedSetoid.{u,v,w} k h) → k :=
  Realization.classDimension ∘ forgetBraiding k h

@[simp] theorem classDimension_mk (P : BraidedRealization k h) :
    classDimension (Quotient.mk (braidedSetoid k h) P) = TensorCategory.globalDim k P.C := rfl

variable (h)

set_option linter.checkUnivs false in
abbrev DimensionFiber (z : k) :=
  {x : Quotient (braidedSetoid.{u,v,w} k h) // classDimension x = z}

def pseudoUnitaryClasses :
    Quotient ((braidedSetoid.{u,v} ℂ h).comap
      (Subtype.val : {P : BraidedRealization ℂ h // IsPseudoUnitary P.C} → _)) ≃
      DimensionFiber h (t.globalFPDim : ℂ) :=
  quotientFiberEquiv _ _ _ Subtype.val (fun P => P.val.toRealization.pseudoUnitary_iff.mp P.property)
    (fun P eq => ⟨⟨P,P.toRealization.pseudoUnitary_iff.mpr eq⟩,(braidedSetoid ℂ h).refl P⟩)

def pseudoUnitaryCount := Nat.card (DimensionFiber.{1,0} h (t.globalFPDim : ℂ))

end CatLib.FusionTable.BraidedRealization
