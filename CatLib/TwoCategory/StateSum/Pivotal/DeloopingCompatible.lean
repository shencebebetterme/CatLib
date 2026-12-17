/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:12:05 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.Delooping
public import CatLib.TwoCategory.StateSum.Pivotal.Loops

/-! # Horizontal compatibility on a delooping

A double-dual lift determines both pairings up to a common comparison.
This identifies the adjunctions obtained from an ordinary pivot with
the pasted, reversed and identity adjunctions on its delooping.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false

namespace FusionCenter.Pairings
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C] {X : C}

/-- Equal lifts give one isomorphism of the dual objects preserving both
pairings. The two cap equations determine the comparison in either order. -/
theorem exists_comparison (P Q : Pairings X) (h : P.liftIso = Q.liftIso) :
    ∃ e : P.dual ≅ Q.dual,
      P.forward.coevaluation' ≫ X ◁ e.hom = Q.forward.coevaluation' ∧
      e.hom ▷ X ≫ Q.forward.evaluation' = P.forward.evaluation' ∧
      P.backward.coevaluation' ≫ e.hom ▷ X = Q.backward.coevaluation' ∧
      X ◁ e.hom ≫ Q.backward.evaluation' = P.backward.evaluation' := by
  obtain ⟨g,hg⟩ := (Frobenius.PivotalTransport.compatible_iff Q P (𝟙 X)).mpr
    (by erw [h, Category.id_comp, (doubleDual C).map_id, Category.comp_id])
  obtain ⟨e,⟨a,b⟩,_⟩ := existsUnique_rightDualIso P.forward Q.forward
  obtain ⟨f,⟨c,d⟩,_⟩ := existsUnique_leftDualIso P.backward Q.backward
  have r : g = e.hom := by
    have v := hg.forward
    rw [whiskerLeft_id, Category.id_comp, ← b] at v
    apply (cancel_mono (λ_ Q.dual).inv).mp
    exact (@tensorRightHomEquiv_whiskerRight_comp_evaluation C _ _ X P.dual Q.right g).symm.trans
      ((congrArg (@tensorRightHomEquiv C _ _ P.dual X Q.dual (𝟙_ C) Q.forward) v).trans
        (@tensorRightHomEquiv_whiskerRight_comp_evaluation C _ _ X P.dual Q.right e.hom))
  have l : g = f.hom := by
    have v := hg.backward
    rw [id_whiskerRight, Category.id_comp, ← d] at v
    let q : HasLeftDual X := {leftDual := Q.dual, exact := Q.backward}
    apply (cancel_mono (ρ_ Q.dual).inv).mp
    exact (@tensorLeftHomEquiv_whiskerLeft_comp_evaluation C _ _ P.dual X q g).symm.trans
      ((congrArg (@tensorLeftHomEquiv C _ _ P.dual Q.dual X (𝟙_ C) Q.backward) v.symm).trans
        (@tensorLeftHomEquiv_whiskerLeft_comp_evaluation C _ _ P.dual X q f.hom))
  rw [← l, r] at c d
  exact ⟨e,a,b,c,d⟩

/-- Swapping the pairings attached to `s : X ≅ X**` gives the inverse
mate of `s` on `X*`. -/
theorem swap_ofLift (s : X ≅ (doubleDual C).obj X) :
    (ofLift s).swap.liftIso = (dualIso s).symm := by
  have t : (ofLift s).secondIso = s := by
    have e := liftIso_ofLift s
    have q : (ofLift s).firstIso = Iso.refl _ := rightDualIso_id _
    rw [liftIso, q] at e
    apply Iso.ext
    have a := congrArg Iso.hom e
    simp [dualIso] at a
    exact (Category.comp_id _).symm.trans a
  have q : (ofLift s).swap.firstIso = s.symm := by
    change (ofLift s).secondIso.symm = _
    rw [t]
  have r : (ofLift s).swap.secondIso = Iso.refl _ := rightDualIso_id _
  rw [liftIso, r, q]
  apply Iso.ext
  rw [Iso.trans_hom, Iso.refl_hom, Category.id_comp]
  rfl

end FusionCenter.Pairings

namespace TwoCategory.StateSum

/-- The lift of a loop determines its ambidextrous adjunction up to
a comparison identifying all four cups and caps. -/
def Ambi.comparisonOfLiftIso {B : Type*} [Bicategory B] {X : B}
    [RightRigidCategory (X ⟶ X)] {f : X ⟶ X} (a b : Ambi f)
    (h : a.pairings.liftIso = b.pairings.liftIso) : a.Comparison b := by
  let E := a.pairings.exists_comparison b.pairings h
  exact ⟨E.choose, E.choose_spec.1, E.choose_spec.2.1, E.choose_spec.2.2.1, E.choose_spec.2.2.2⟩

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (p : PivotalStructure C)

section
variable {A B D : MonoidalSingleObj C} {f : A ⟶ B} {g : B ⟶ D}

/-- Read both adjunctions in the original monoidal category. -/
def Ambi.singlePairings (a : Ambi f) : Pairings (f : C) :=
  ⟨a.star, singlePairing C A B f a.star a.out, singlePairing C B A a.star f a.back⟩

def Ambi.singleComparison (a b : Ambi f)
    (h : a.singlePairings.liftIso = b.singlePairings.liftIso) : a.Comparison b := by
  let E := a.singlePairings.exists_comparison b.singlePairings h
  exact ⟨E.choose, E.choose_spec.1, E.choose_spec.2.1, E.choose_spec.2.2.1, E.choose_spec.2.2.2⟩

theorem Ambi.single_comp_liftIso (a : Ambi f) (b : Ambi g) :
    (a.comp b).singlePairings.liftIso = (a.singlePairings.tensor b.singlePairings).liftIso := by
  apply Iso.ext
  have h := (Frobenius.PivotalTransport.compatible_iff
    (a.singlePairings.tensor b.singlePairings) (a.comp b).singlePairings (𝟙 ((f : C) ⊗ (g : C)))).mp
    ⟨𝟙 _, by
      erw [id_whiskerRight, whiskerLeft_id, Category.id_comp], by
      erw [id_whiskerRight, whiskerLeft_id, Category.id_comp]⟩
  erw [Category.id_comp, (doubleDual C).map_id, Category.comp_id] at h
  exact h
end

/-- The planar adjunctions from a pivotal category respect reversal,
identity strands and horizontal composition. -/
def deloopCompatible : Compatible (deloop p) where
  flip {A B} f := by
    apply Ambi.singleComparison
    change (Pairings.ofLift (p.iso.app ((f : C)ᘁ : C))).liftIso =
      (Pairings.ofLift (p.iso.app f)).swap.liftIso
    rw [Pairings.liftIso_ofLift, Pairings.swap_ofLift]
    exact Iso.ext (pivotal_dual_component p (Iso.ext (pivotal_unit_component p)) f)
  identity A := by
    apply Ambi.singleComparison
    change (Pairings.ofLift (p.iso.app (𝟙_ C))).liftIso = (Pairings.unit (C := C)).liftIso
    rw [Pairings.liftIso_ofLift]
    exact Iso.ext (pivotal_unit_component p)
  comp {A B D} f g := by
    apply Ambi.singleComparison
    rw [Ambi.single_comp_liftIso]
    change (Pairings.ofLift (p.iso.app ((f : C) ⊗ (g : C)))).liftIso =
      ((Pairings.ofLift (p.iso.app f)).tensor (Pairings.ofLift (p.iso.app g))).liftIso
    rw [Pairings.liftIso_tensor, Pairings.liftIso_ofLift, Pairings.liftIso_ofLift,
      Pairings.liftIso_ofLift]
    exact Iso.ext (p.tensor f g)

end TwoCategory.StateSum
end CatLib
