/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:23:14 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.RibbonMarking
public import CatLib.Modular.MugerNondegeneracy

/-! # Restricting a change of marking to nondegenerate realizations

Reindexing preserves the Müger center and the nonsingularity of the
S-matrix. Orbit and fiber maps therefore restrict to both subfamilies.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable
open CategoryTheory TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u v w u' v'

variable {k : Type w} [Field k] [IsAlgClosed k]
  {n : ℕ} {t : FusionTable n} {unit dual} {h : t.Laws unit dual}
variable (k h)
attribute [local instance] Abelian.hasFiniteBiproducts

namespace BraidedRealization

/-- The nondegenerate braided subfamily. -/
def nondegenerateMarkings :
    MarkingFamily t.automorphisms (Setoid.comap
      (Subtype.val : {P : BraidedRealization.{u,v,w} k h // IsMugerNondegenerate P.C} → _)
      (braidedSetoid k h)) :=
  (markings k h).restrict _ (fun _ _ e => e)

theorem nondegenerate_smul_mk_iff
    (P Q : {P : BraidedRealization.{u,v,w} k h // IsMugerNondegenerate P.C}) (σ : t.automorphisms) :
    σ • Quotient.mk (nondegenerateMarkings k h).marked P = Quotient.mk _ Q ↔
      P.val.Carries Q.val σ :=
  Quotient.eq.trans (P.val.changeMarking_iff Q.val σ)

end BraidedRealization

namespace RibbonRealization

/-- Modular realizations, retaining the ribbon in both quotients. -/
def modularMarkings :
    MarkingFamily t.automorphisms (Setoid.comap
      (Subtype.val : {P : RibbonRealization.{u,v,w} k h // P.ribbon.IsModular k} → _)
      (ribbonSetoid k h)) :=
  (markings k h).restrict _ (fun _ _ e => e)

theorem modular_smul_mk_iff
    (P Q : {P : RibbonRealization.{u,v,w} k h // P.ribbon.IsModular k}) (σ : t.automorphisms) :
    σ • Quotient.mk (modularMarkings k h).marked P = Quotient.mk _ Q ↔
      P.val.Carries Q.val σ :=
  Quotient.eq.trans (P.val.changeMarking_iff Q.val σ)

def underlyingNondegenerate
    (P : {P : RibbonRealization.{u,v,w} k h // P.ribbon.IsModular k}) :
    {Q : BraidedRealization.{u,v,w} k h // IsMugerNondegenerate Q.C} :=
  ⟨P.val.toBraidedRealization,by
    let := BraidedFusionCategory.ofExisting k P.val.C
    exact P.val.ribbon.isMugerNondegenerate_of_isModular k P.property⟩

/-- Drop the modular ribbon but remember the numbering and nondegeneracy. -/
def forgetMarkedModularRibbon :
    Quotient (modularMarkings.{u,v} k h).marked →
      Quotient (BraidedRealization.nondegenerateMarkings.{u,v} k h).marked :=
  Quotient.map (underlyingNondegenerate k h) (fun _ _ e => e.1)

theorem forgetMarkedModularRibbon_smul (σ : t.automorphisms)
    (x : Quotient (modularMarkings.{u,v} k h).marked) :
    forgetMarkedModularRibbon k h (σ • x) = σ • forgetMarkedModularRibbon k h x := by
  obtain ⟨P,rfl⟩ := Quotient.exists_rep x
  rfl

/-- A permutation stabilizes the modular class exactly when it stabilizes
the underlying braided class and preserves the simple twists. -/
theorem mem_modular_stabilizer_iff
    (P : {P : RibbonRealization.{u,v,w} k h // P.ribbon.IsModular k}) (σ : t.automorphisms) :
    σ ∈ MulAction.stabilizer t.automorphisms (Quotient.mk (modularMarkings k h).marked P) ↔
      σ ∈ MulAction.stabilizer t.automorphisms
        (forgetMarkedModularRibbon k h (Quotient.mk _ P)) ∧
      ∀ i, P.val.twists i = P.val.twists (σ.val i) :=
  (modular_smul_mk_iff k h P P σ).trans
    (and_congr_left' (BraidedRealization.nondegenerate_smul_mk_iff k h
      (underlyingNondegenerate k h P) (underlyingNondegenerate k h P) σ).symm)

end RibbonRealization
end CatLib.FusionTable
