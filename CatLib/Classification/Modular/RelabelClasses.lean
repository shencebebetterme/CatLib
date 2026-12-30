/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:12:55 +08:00
-/
module

public import CatLib.Classification.Modular.RuleClasses
public import CatLib.FusionCategory.Grothendieck.RealizationRelabel

/-! # Reindexing structural classifications of a fusion rule

Only the based-ring identification changes. Consequently the induced
bijection of classes is independent of the chosen labeling.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable
open CategoryTheory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe u v w

variable {n m : ℕ} {t : FusionTable n} {s : FusionTable m} {a b c d}

variable (h : t.Laws a b) (g : s.Laws c d) (e : Relabels t s)

section
variable (k : Type w) [Field k] [IsAlgClosed k]

def Realization.tensorClassesRelabel :
    Quotient (tensorSetoid.{u,v,w} k h) ≃ Quotient (tensorSetoid.{u,v,w} k g) :=
  quotientEquivOfCover _ _ (fun P => P.relabel g e) (fun _ _ => Iff.rfl)
    (fun P => ⟨P.relabel h e.symm,(tensorSetoid k g).refl P⟩)

def BraidedRealization.braidedClassesRelabel :
    Quotient (braidedSetoid.{u,v,w} k h) ≃ Quotient (braidedSetoid.{u,v,w} k g) :=
  quotientEquivOfCover _ _ (fun P => P.relabel g e) (fun _ _ => Iff.rfl)
    (fun P => ⟨P.relabel h e.symm,(braidedSetoid k g).refl P⟩)

def RibbonRealization.ribbonClassesRelabel :
    Quotient (ribbonSetoid.{u,v,w} k h) ≃ Quotient (ribbonSetoid.{u,v,w} k g) :=
  quotientEquivOfCover _ _ (fun P => P.relabel g e) (fun _ _ => Iff.rfl)
    (fun P => ⟨P.relabel h e.symm,(ribbonSetoid k g).refl P⟩)

end

def BraidedRealization.nondegenerateClassesRelabel :
    Quotient (nondegenerateSetoid.{u,v} h) ≃ Quotient (nondegenerateSetoid.{u,v} g) :=
  quotientEquivOfCover _ _ (fun P => ⟨P.val.relabel g e,P.property⟩) (fun _ _ => Iff.rfl)
    (fun P => ⟨⟨P.val.relabel h e.symm,P.property⟩,(nondegenerateSetoid g).refl P⟩)

def RibbonRealization.modularClassesRelabel :
    Quotient (modularSetoid.{u,v} h) ≃ Quotient (modularSetoid.{u,v} g) :=
  quotientEquivOfCover _ _ (fun P => ⟨P.val.relabel g e,P.property⟩) (fun _ _ => Iff.rfl)
    (fun P => ⟨⟨P.val.relabel h e.symm,P.property⟩,(modularSetoid g).refl P⟩)

end CatLib.FusionTable
