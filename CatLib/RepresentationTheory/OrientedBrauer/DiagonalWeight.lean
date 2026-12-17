/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:08:33 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.PairNaturality
public import CatLib.RepresentationTheory.OrientedBrauer.PolynomialWeights

/-! # Diagonal coefficients of postcomposition

Use the dual of a balanced row as a test object. Under the Hom
adjunction, postcomposition on maps from this object acts on the
suffix of the matching. Its diagonal entries are stable weights.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {k : Type} [Field k] {t : k} {σ : Option k} {l m S : List Bool}
local notation "w" => word t σ
local notation "V" => strand t σ
local notation "M" => Matching (dualColor σ)

/-- Concatenate two rows using only associators and the unit. -/
def appendIso (t : k) (σ : Option k) : ∀ l S : List Bool,
    word t σ l ⊗ word t σ S ≅ word t σ (l ++ S)
  | [], _ => λ_ _
  | x :: l, S => (α_ _ _ _) ≪≫ whiskerLeftIso (strand t σ x) (appendIso t σ l S)

theorem appendIso_natural (l : List Bool) (f : w S ⟶ w S) :
    w l ◁ f ≫ (appendIso t σ l S).hom = (appendIso t σ l S).hom ≫ onSuffix f l := by
  induction l with
  | nil => exact leftUnitor_naturality f
  | cons x l ih =>
    simp only [appendIso, Iso.trans_hom, whiskerLeftIso_hom, word, onSuffix]
    erw [associator_naturality_right_assoc, ← whiskerLeft_comp, ih, whiskerLeft_comp,
      Category.assoc]

variable {X : Word t σ}

/-- Transport an endomorphism to the flattened row. -/
def flatEnd (p : X ⟶ X) :
    w (prepend σ X.boundary []) ⟶ w (prepend σ X.boundary []) :=
  (flatten t σ X.boundary []).inv ≫ p ▷ w [] ≫ (flatten t σ X.boundary []).hom

theorem rowIso_end (p : X ⟶ X) :
    p ≫ (rowIso X).hom = (rowIso X).hom ≫ flatEnd p := by
  simp only [rowIso, Iso.trans_hom, Iso.symm_hom, flatEnd, Category.assoc,
    Iso.hom_inv_id_assoc]
  exact rightUnitor_inv_naturality_assoc p _

/-- The dual of a row, used as a test object. -/
abbrev testWord (t : k) (σ : Option k) (l : List Bool) := (word t σ l)ᘁ

def testEquiv (l : List Bool) (X : Word t σ) :
    (testWord t σ l ⟶ X) ≃ₗ[k] (𝟙_ (Word t σ) ⟶ w (l ++ prepend σ X.boundary [])) :=
  (Linear.homCongr k (ρ_ (testWord t σ l)).symm (Iso.refl X)).trans
    ((tensorLeftHomLinearEquiv k (𝟙_ _) (w l) (testWord t σ l) X).trans
      (Linear.homCongr k (Iso.refl _)
        (whiskerLeftIso (w l) (rowIso X) ≪≫ appendIso t σ l _)))

theorem testEquiv_apply (a : testWord t σ l ⟶ X) :
    testEquiv l X a =
      tensorLeftHomEquiv (𝟙_ _) (w l) (testWord t σ l) X
        ((ρ_ (testWord t σ l)).hom ≫ a) ≫ w l ◁ (rowIso X).hom ≫
        (appendIso t σ l _).hom := by
  simp only [testEquiv, LinearEquiv.trans_apply, Linear.homCongr_apply, Iso.refl_hom,
    Iso.refl_inv, Iso.symm_inv, Iso.trans_hom, whiskerLeftIso_hom, Category.comp_id,
    Category.id_comp]
  rfl

theorem testEquiv_natural (a : testWord t σ l ⟶ X) (p : X ⟶ X) :
    testEquiv l X (a ≫ p) = testEquiv l X a ≫ onSuffix (flatEnd p) l := by
  rw [testEquiv_apply, testEquiv_apply, ← Category.assoc (ρ_ _).hom a p,
    tensorLeftHomEquiv_naturality _ p,
    Category.assoc, ← whiskerLeft_comp_assoc, rowIso_end, whiskerLeft_comp,
    Category.assoc, appendIso_natural, Category.assoc, Category.assoc]

theorem Circuit.onSuffix {f : w S ⟶ w S} (e : Circuit f) (l : List Bool) :
    Circuit (OrientedBrauer.onSuffix f l) := by
  induction l with
  | nil => exact e
  | cons x l ih => exact ih.under x

def diagonalWeight (p : X ⟶ X) : Weight k (dualColor σ) (prepend σ X.boundary []) :=
  fun l a => coefficient t σ a (a.value t σ ≫ onSuffix (flatEnd p) l)

theorem diagonalWeight_stable (s : Standard σ) (p : X ⟶ X) :
    Weight.Stable (diagonalWeight p) := by
  intro l m a b h
  obtain ⟨g,e⟩ := h.realized t
  have preserved : Circuit (flatEnd p) := encodes_all p []
  have member := (preserved.onSuffix l).preserves (value_mem a)
  unfold diagonalWeight
  rw [← (g.separates s _).coefficient_comp s a b e member, Category.assoc,
    (g.disjoint (t := t)).natural, ← Category.assoc, e]

end CatLib.OrientedBrauer
