/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:01:23 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Braided.Symmetry
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-! # Reversing pseudonaturality by mates

The cancellation modification identifies the negative crossing square
with the mate of the positive one, even when the chosen cancellations
are not adjoint triangles. Adjointification here preserves the unit.
The argument uses Mathlib's mates correspondence for arbitrary
bicategories.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}

namespace Crossing

section
omit [Strict B]

variable {A C D E : B} {f : A ⟶ C} {g : D ⟶ E}
    (p : Bicategory.Equivalence A D) (q : Bicategory.Equivalence C E)

/-- The cancellation square for two mutually inverse horizontal arrows
is equivalent to the mate equation. -/
theorem mate_iff_cancel (s : f ≫ q.hom ≅ p.hom ≫ g) (t : g ≫ q.inv ≅ p.inv ≫ f) :
    mateEquiv p.adj q.adj s.hom = t.inv ↔
      whiskerLeftIso f q.unit.symm ≪≫ ρ_ _ ≪≫ (λ_ _).symm =
        paste s t ≪≫ whiskerRightIso p.unit.symm f := by
  rw [mateEquiv_eq_iff, Iso.ext_iff]
  change (λ_ f).inv ≫ p.unit.hom ▷ f ≫ (α_ _ _ _).hom ≫ p.hom ◁ t.inv =
    ((ρ_ f).inv ≫ f ◁ q.unit.hom ≫ (α_ _ _ _).inv ≫ s.hom ▷ q.inv) ≫ (α_ _ _ _).hom ↔ _
  conv_lhs =>
    rw [← cancel_epi ((f ◁ q.unit.inv) ≫ (ρ_ f).hom),
      ← cancel_mono ((p.hom ◁ t.hom) ≫ (α_ _ _ _).inv ≫ p.unit.inv ▷ f)]
  simp [paste]

/-- The transpose of a comparison of left adjoints, oriented in the
same direction by using the inverse comparison. -/
def inverseCell (r : Bicategory.Equivalence A D) (a : p.hom ≅ r.hom) :
    p.inv ≅ r.inv := conjugateIsoEquiv p.adj r.adj a.symm

/-- Mating a modification square reverses both horizontal arrows and
conjugates both vertical comparisons. -/
theorem mate_naturality (r : Bicategory.Equivalence A D) (s : Bicategory.Equivalence C E)
    (a : p.hom ≅ r.hom) (b : q.hom ≅ s.hom)
    (u : f ≫ q.hom ≅ p.hom ≫ g) (v : f ≫ s.hom ≅ r.hom ≫ g)
    (h : whiskerLeftIso f b ≪≫ v = u ≪≫ whiskerRightIso a g) :
    mateEquiv p.adj q.adj u.hom ≫ g ◁ (inverseCell q s b).hom =
      (inverseCell p r a).hom ▷ f ≫ mateEquiv r.adj s.adj v.hom := by
  have h' : f ◁ b.inv ≫ u.hom = v.hom ≫ a.inv ▷ g := by
    have k := congrArg Iso.hom h
    change f ◁ b.hom ≫ v.hom = u.hom ≫ a.hom ▷ g at k
    rw [← cancel_epi (f ◁ b.hom), ← cancel_mono (a.hom ▷ g)]
    simp [k]
  change rightAdjointSquareConjugate.vcomp (mateEquiv p.adj q.adj u.hom)
      (conjugateEquiv q.adj s.adj b.inv) =
    rightAdjointConjugateSquare.vcomp (conjugateEquiv p.adj r.adj a.inv)
      (mateEquiv r.adj s.adj v.hom)
  rw [← Bicategory.mateEquiv_conjugateEquiv_vcomp, ← Bicategory.conjugateEquiv_mateEquiv_vcomp]
  exact congrArg (mateEquiv p.adj s.adj) h'

/-- A conjugate is the unique comparison compatible with the
specified units of the two adjunctions. -/
theorem inverseCell_iff (r : Bicategory.Equivalence A D) (a : p.hom ≅ r.hom)
    (z : p.inv ≅ r.inv) :
    inverseCell p r a = z ↔
      p.unit.symm = whiskerRightIso a p.inv ≪≫ whiskerLeftIso r.hom z ≪≫ r.unit.symm := by
  have h := mate_iff_cancel (f := 𝟙 A) (g := 𝟙 D) p r
    (λ_ _ ≪≫ a.symm ≪≫ (ρ_ _).symm) (λ_ _ ≪≫ z.symm ≪≫ (ρ_ _).symm)
  rw [Iso.ext_iff]
  change conjugateEquiv p.adj r.adj a.inv = z.hom ↔ _
  rw [conjugateEquiv_apply]
  conv_lhs =>
    rw [← cancel_epi (ρ_ p.inv).hom, ← cancel_mono (λ_ r.inv).inv]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Category.assoc] at h
  rw [h]
  simp [Iso.ext_iff, paste]
  conv_lhs =>
    rw [← Category.assoc _ p.unit.inv, ← Category.assoc, cancel_mono]
  conv_rhs =>
    rw [← cancel_epi (a.inv ▷ r.inv ≫ p.hom ◁ z.inv)]
    simp only [Category.assoc, whisker_exchange_assoc a.hom z.inv]
    simp
  simp [eq_comm]

end

/-- The chosen inverse square is the mate of the original pseudonaturality
square. This holds on arbitrary 1-cells in both variables. -/
theorem mate_slide (c : CrossingEquivalence G) {X X' Y Y' : B}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    mateEquiv (c.component X Y).adj (c.component X' Y').adj (c.forward.slide f g).hom =
      (c.backward.slide g f).inv :=
  (mate_iff_cancel (c.component X Y) (c.component X' Y') _ _).mpr (c.cancel.natural f g)

end Crossing
end CatLib.TwoCategory.Gray
