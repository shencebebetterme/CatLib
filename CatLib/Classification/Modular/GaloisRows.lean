/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:53:36 +08:00
-/
module

public import CatLib.Classification.OrbitSizes
public import CatLib.Classification.Modular.RankClasses
public import CatLib.FusionCategory.Dimension.GaloisEquivalence
public import CatLib.FusionCategory.Grothendieck.ConjugateRealization

/-! # Galois orbits on actual equivalence classes

A single complex field automorphism acts on all simple labels. At
fixed rank the numbering is forgotten. For realizations with fixed
fusion rules the equivalence may likewise relabel the simples.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionTable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u v

/-- Equivalence to some scalar conjugate of the second class. -/
def GaloisRelated {X : Type*} (a : (ℂ ≃+* ℂ) → X → X) (x y : X) : Prop :=
  ∃ σ, x = a σ y

namespace FusionTable.RibbonRealization
variable {n : ℕ} {t : FusionTable n} {unit dual} {h : t.Laws unit dual}

def Modular.conjugate (P : Modular.{u,v} h) (σ : ℂ ≃+* ℂ) : Modular.{u,v} h :=
  ⟨P.val.conjugate σ,(P.val.conjugate_modular_iff σ).mpr P.property⟩

def onRibbon (σ : ℂ ≃+* ℂ) : Quotient (modularSetoid.{u,v} h) → Quotient (modularSetoid h) :=
  Quotient.map (fun P => P.conjugate σ)
    (fun P Q a => RibbonStructure.EquivalentOver.conjugateScalars
      (k := ℂ) (r := P.val.ribbon) (s := Q.val.ribbon) a σ)

def onBraided (σ : ℂ ≃+* ℂ) :
    Quotient (underlyingBraidedSetoid.{u,v} h) → Quotient (underlyingBraidedSetoid h) :=
  Quotient.map (fun P => P.conjugate σ) (fun _ _ ⟨E⟩ => ⟨E.conjugateScalars σ⟩)

abbrev RibbonOrbit (h : t.Laws unit dual) := GaloisRelated (onRibbon.{u,v} (h := h))
abbrev BraidedOrbit (h : t.Laws unit dual) := GaloisRelated (onBraided.{u,v} (h := h))

theorem ribbonOrbit_mk (P Q : Modular.{u,v} h) :
    RibbonOrbit h (Quotient.mk _ P) (Quotient.mk _ Q) ↔
      ∃ σ, P.val.ribbon.EquivalentOver ℂ (Q.conjugate σ).val.ribbon := by
  exact exists_congr fun _ => Quotient.eq

theorem braidedOrbit_mk (P Q : Modular.{u,v} h) :
    BraidedOrbit h (Quotient.mk _ P) (Quotient.mk _ Q) ↔
      ∃ σ, Nonempty (LinearBraidedEquivalence ℂ P.val.C (Q.conjugate σ).val.C) := by
  exact exists_congr fun _ => Quotient.eq

end FusionTable.RibbonRealization

namespace ModularRankModel
variable {n : ℕ}

def conjugate (P : ModularRankModel.{u} n) (σ : ℂ ≃+* ℂ) : ModularRankModel.{u} n := by
  let r := P.twist
  have m := (conjugate_isModular_iff r σ).mpr P.modular.modular
  letI := FusionCategory.conjugate (C := P.carrier) σ
  letI := BraidedFusionCategory.ofExisting ℂ P.carrier
  letI := PremodularCategory.ofRibbon ℂ r
  exact { carrier := P.carrier, modular := ModularFusionCategory.ofModular ℂ m,
          numbering := P.numbering }

def onRibbon (σ : ℂ ≃+* ℂ) : Classes.{u} n → Classes.{u} n :=
  Quotient.map (fun P => P.conjugate σ)
    (fun P Q a => RibbonStructure.EquivalentOver.conjugateScalars
      (k := ℂ) (r := P.twist) (s := Q.twist) a σ)

def onBraided (σ : ℂ ≃+* ℂ) : BraidedClasses.{u} n → BraidedClasses.{u} n :=
  Quotient.map (fun P => P.conjugate σ) (fun _ _ ⟨E⟩ => ⟨E.conjugateScalars σ⟩)

abbrev RibbonOrbit (n : ℕ) := GaloisRelated (onRibbon.{u} (n := n))
abbrev BraidedOrbit (n : ℕ) := GaloisRelated (onBraided.{u} (n := n))

theorem ribbonOrbit_mk (P Q : ModularRankModel.{u} n) :
    RibbonOrbit n (Quotient.mk _ P) (Quotient.mk _ Q) ↔
      ∃ σ, RibbonStructure.EquivalentAfterConjugation (k := ℂ) (C := P.carrier)
        (D := Q.carrier) P.twist Q.twist σ := by
  exact exists_congr fun σ =>
    (Quotient.eq (r := ribbonSetoid n) (x := P) (y := Q.conjugate σ)).trans
      (RibbonStructure.equivalentOver_iff_isRibbonEquivalent ℂ P.twist (Q.conjugate σ).twist)

theorem braidedOrbit_mk (P Q : ModularRankModel.{u} n) :
    BraidedOrbit n (Quotient.mk _ P) (Quotient.mk _ Q) ↔
      ∃ σ, Nonempty (LinearBraidedEquivalence ℂ P.carrier (Q.conjugate σ).carrier) := by
  exact exists_congr fun _ => Quotient.eq

end ModularRankModel
end CatLib
