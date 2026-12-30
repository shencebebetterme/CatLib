/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:26:50 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.MarkedChoices
public import CatLib.FusionCategory.Grothendieck.ModularMarking
public import CatLib.Modular.DataEquiv
public import CatLib.Modular.NondegenerateSMatrix

/-! # The fiber of the modular forgetful map

The marked fiber over a nondegenerate braided category parametrizes its
actual modular ribbons. In characteristic zero every ribbon on the given
category is modular. Neither statement asserts that a ribbon exists.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable
open CategoryTheory MulAction
attribute [local instance] BraidedFusionCategory.ofExisting Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe u v w
variable {k : Type w} [Field k] [IsAlgClosed k]
  {n : ℕ} {t : FusionTable n} {unit dual} {h : t.Laws unit dual}

namespace RibbonRealization
variable (k h)

/-- Restrict the ribbon square to modular and nondegenerate realizations. -/
def modularSquare :
    IsOrbitProjection.Square t.automorphisms (modularMarkings.{u,v} k h).forget
      (BraidedRealization.nondegenerateMarkings.{u,v} k h).forget where
  source := (modularMarkings k h).projection
  target := (BraidedRealization.nondegenerateMarkings k h).projection
  upper := forgetMarkedModularRibbon k h
  lower := Quotient.map (underlyingNondegenerate k h) (fun _ _ ⟨E,_⟩ => ⟨E⟩)
  equivariant := forgetMarkedModularRibbon_smul k h
  commutes x := Quotient.inductionOn x fun _ => rfl

end RibbonRealization

namespace BraidedRealization
variable (P : BraidedRealization.{u,v,w} k h) (nd : IsMugerNondegenerate P.C)

abbrev modularFiber :=
  (RibbonRealization.modularSquare k h).fiber
    (Quotient.mk (nondegenerateMarkings k h).marked ⟨P,nd⟩)

/-- A modular ribbon on the fixed marked category represents a unique
point of the modular fiber and every point is obtained this way. -/
def modularFiberEquiv : {r : RibbonStructure P.C // r.IsModular k} ≃ P.modularFiber nd := by
  refine Equiv.ofBijective
    (fun r => ⟨Quotient.mk (RibbonRealization.modularMarkings k h).marked
      ⟨⟨P,r.val⟩,r.property⟩,rfl⟩) ⟨?_,?_⟩
  · intro r s e
    apply Subtype.ext
    apply P.ribbonFiberEquiv.injective
    exact Subtype.ext (Quotient.sound (s := RibbonRealization.markedSetoid k h)
      (Quotient.exact (s := (RibbonRealization.modularMarkings k h).marked)
        (a := ⟨⟨P,r.val⟩,r.property⟩) (b := ⟨⟨P,s.val⟩,s.property⟩) (congrArg Subtype.val e)))
  · rintro ⟨q,hq⟩
    obtain ⟨⟨Q,mQ⟩,rfl⟩ := Quotient.exists_rep q
    have b : Q.toBraidedRealization.Carries P 1 :=
      Quotient.exact (s := (nondegenerateMarkings k h).marked)
        (a := RibbonRealization.underlyingNondegenerate k h ⟨Q,mQ⟩) (b := ⟨P,nd⟩) hq
    let y : P.ribbonChoiceFiber :=
      ⟨Quotient.mk _ Q,Quotient.sound (s := markedSetoid k h) b⟩
    obtain ⟨r,e⟩ := P.ribbonFiberEquiv.surjective y
    have a : (RibbonRealization.mk P r).Carries Q 1 :=
      Quotient.exact (s := RibbonRealization.markedSetoid k h) (congrArg Subtype.val e)
    obtain ⟨E,f,_⟩ := (RibbonRealization.carries_iff_labels _ _ _).mp a
    have mr := (ModularDataEquiv.ofPreservesTwist k r Q.ribbon E f).modular_iff.mpr mQ
    exact ⟨⟨r,mr⟩,Subtype.ext (Quotient.sound (s := (RibbonRealization.modularMarkings k h).marked)
      (a := ⟨⟨P,r⟩,mr⟩) (b := ⟨Q,mQ⟩) a)⟩

/-- The fiber after forgetting the numbering consists of modular
ribbons on the given category modulo braided autoequivalence. -/
def modularChoiceClasses :
    Quotient (P.ribbonChoiceSetoid.comap
      (Subtype.val : {r : RibbonStructure P.C // r.IsModular k} → _)) ≃
      {q // (RibbonRealization.modularSquare k h).lower q =
        (nondegenerateMarkings k h).forget (Quotient.mk _ ⟨P,nd⟩)} := by
  let S := RibbonRealization.modularSquare k h
  let b := Quotient.mk (nondegenerateMarkings k h).marked ⟨P,nd⟩
  let f := S.onFiber b ∘ P.modularFiberEquiv nd
  have onto : Function.Surjective f :=
    (S.fiberProjection b).surjective.comp (P.modularFiberEquiv nd).surjective
  refine (Quotient.congrRight ?_).trans (Setoid.quotientKerEquivOfSurjective f onto)
  intro r s
  change _ ↔ f r = f s
  rw [Subtype.ext_iff]
  exact (Quotient.eq (r := (RibbonRealization.ribbonSetoid k h).comap
    (Subtype.val : {Q : RibbonRealization k h // Q.ribbon.IsModular k} → _))
    (x := ⟨⟨P,r.val⟩,r.property⟩) (y := ⟨⟨P,s.val⟩,s.property⟩)).symm

/-- In characteristic zero nondegeneracy already ensures modularity for
each ribbon that exists. -/
def ribbonModularFiberEquiv [CharZero k] : RibbonStructure P.C ≃ P.modularFiber nd :=
  (Equiv.subtypeUnivEquiv
    (fun r : RibbonStructure P.C => r.isModular_of_isMugerNondegenerate k nd)).symm.trans
      (P.modularFiberEquiv nd)

/-- The unmarked fiber at a nondegenerate braided class in characteristic
zero can be computed among all ribbons on any representative. -/
def ribbonClassesOverNondegenerate [CharZero k] :
    Quotient P.ribbonChoiceSetoid ≃
      {q // (RibbonRealization.modularSquare k h).lower q =
        (nondegenerateMarkings k h).forget (Quotient.mk _ ⟨P,nd⟩)} :=
  (Quotient.congr (Equiv.subtypeUnivEquiv
    (fun r : RibbonStructure P.C => r.isModular_of_isMugerNondegenerate k nd))
    (fun _ _ => Iff.rfl)).symm.trans (P.modularChoiceClasses nd)

end BraidedRealization
end CatLib.FusionTable
