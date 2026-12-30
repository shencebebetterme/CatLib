/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:51:43 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.BraidedOrbit
public import CatLib.FusionCategory.Grothendieck.ModularMarking
public import CatLib.Classification.Modular.RankClasses

/-! # Pseudo-unitary classes with nondegenerate braiding -/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable.BraidedRealization
open CategoryTheory
attribute [local instance] Abelian.hasFiniteBiproducts
-- Class quotients use both object and hom universes independently.
set_option linter.checkUnivs false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u v
variable {n : ℕ} {t : FusionTable n} {a d} {h : t.Laws a d}

/-- Regard a nondegenerate class as a braided class. -/
def underlying : Quotient (nondegenerateSetoid.{u,v} h) → Quotient (braidedSetoid ℂ h) :=
  Quotient.map Subtype.val (fun _ _ e => e)

variable (h) in
abbrev NondegenerateFiber (z : ℂ) :=
  {x : Quotient (nondegenerateSetoid.{u,v} h) // classDimension (underlying x) = z}

variable (h) in
def nondegeneratePseudoCount := Nat.card (NondegenerateFiber.{1,0} h (t.globalFPDim : ℂ))

/-- When every braiding is nondegenerate, this restriction
retains the entire pseudo-unitary fiber. -/
def nondegenerateFiberEquiv
    (w : ∀ P : BraidedRealization.{u,v} ℂ h, IsMugerNondegenerate P.C) (z : ℂ) :
    NondegenerateFiber.{u,v} h z ≃ DimensionFiber h z :=
  (nondegenerateClassesEquiv h w).subtypeEquiv fun x => by
    obtain ⟨P⟩ := x
    exact Iff.rfl

theorem nondegeneratePseudoCount_eq
    (w : ∀ P : BraidedRealization.{1,0} ℂ h, IsMugerNondegenerate P.C) :
    nondegeneratePseudoCount h = pseudoUnitaryCount h :=
  Nat.card_congr (nondegenerateFiberEquiv w _)

/-- Conjugation preserves the Müger center without any additional
ribbon or positivity hypothesis. -/
def Nondegenerate.conjugate (P : Nondegenerate.{u,v} h) (σ : ℂ ≃+* ℂ) :
    Nondegenerate.{u,v} h := ⟨P.val.conjugate σ,P.property⟩

def onNondegenerate (σ : ℂ ≃+* ℂ) : Equiv.Perm (Quotient (nondegenerateSetoid.{u,v} h)) :=
  conjugateClasses (nondegenerateSetoid h) Nondegenerate.conjugate
    (fun P Q => conjugate_braided P.val Q.val) (fun P => conjugate_symm_braided P.val) σ

def onMarkedNondegenerate (σ : ℂ ≃+* ℂ) :
    Equiv.Perm (Quotient (nondegenerateMarkings.{u,v} ℂ h).marked) :=
  conjugateClasses (nondegenerateMarkings ℂ h).marked Nondegenerate.conjugate
    (fun P Q => conjugate_marked P.val Q.val) (fun P => conjugate_symm_marked P.val) σ

theorem onMarkedNondegenerate_smul (σ : ℂ ≃+* ℂ) (g : t.automorphisms)
    (x : Quotient (nondegenerateMarkings ℂ h).marked) :
    onMarkedNondegenerate σ (g • x) = g • onMarkedNondegenerate σ x := by
  obtain ⟨P⟩ := x
  rfl

theorem forget_onMarkedNondegenerate (σ : ℂ ≃+* ℂ)
    (x : Quotient (nondegenerateMarkings ℂ h).marked) :
    (nondegenerateMarkings ℂ h).forget (onMarkedNondegenerate σ x) =
      onNondegenerate σ ((nondegenerateMarkings ℂ h).forget x) := by
  obtain ⟨P⟩ := x
  rfl

theorem underlying_onNondegenerate (σ : ℂ ≃+* ℂ) (x : Quotient (nondegenerateSetoid h)) :
    underlying (onNondegenerate σ x) = onBraided σ (underlying x) := by
  obtain ⟨P⟩ := x
  rfl

open scoped IntermediateField in
theorem nondegenerate_count_field (P : Realization ℂ h)
    (orbit : ∀ R : Realization.{u,v} ℂ h,
      ∃ σ : ℂ ≃ₐ[ℚ] ℂ, IsPseudoUnitary (R.conjugate σ.toRingEquiv).C) :
    Nat.card (Quotient (nondegenerateSetoid.{u,v} h)) =
      Module.finrank ℚ ℚ⟮(t.globalFPDim : ℂ)⟯ *
        Nat.card (NondegenerateFiber.{u,v} h (t.globalFPDim : ℂ)) := by
  refine Realization.count_field_over (forgetBraiding ℂ h ∘ underlying) onNondegenerate ?_ orbit P
  intro σ x
  rw [Function.comp_apply,underlying_onNondegenerate,forgetBraiding_onBraided]
  rfl

end CatLib.FusionTable.BraidedRealization
