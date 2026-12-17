/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.Modular.VafaEquations
public import CatLib.FusionCategory.Grothendieck.NumberedFusionTable
public import CatLib.FusionCategory.Center.Trace

/-! # Determinants of double braidings on multiplicity spaces

The hexagon gives a determinant identity for three tensor factors in any braided
linear category. Applied to fusion channels, it yields the Vafa equations.
-/

@[expose] public section
noncomputable section

namespace CatLib.Vafa

open CatLib.FusionCenter

open CategoryTheory CategoryTheory.MonoidalCategory CatLib

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]

/-- Determinant of the endomorphism induced on a multiplicity space by postcomposition. -/
def homDet (W : C) {X : C} (f : X ⟶ X) : k := LinearMap.det (Linear.rightComp k W f)

private theorem homDet_comp (W : C) {X : C} (f g : X ⟶ X) :
    homDet k W (f ≫ g) = homDet k W f * homDet k W g := by
  unfold homDet
  have h : Linear.rightComp k W (f ≫ g) = (Linear.rightComp k W g).comp (Linear.rightComp k W f) :=
    LinearMap.ext fun h => (Category.assoc h f g).symm
  rw [h, LinearMap.det_comp, mul_comm]

private theorem homDet_conj (W : C) {X Y : C} (s : X ≅ Y) (f : Y ⟶ Y) :
    homDet k W (s.hom ≫ f ≫ s.inv) = homDet k W f := by
  let e := Linear.homCongr k (Iso.refl W) s.symm
  have he : Linear.rightComp k W (s.hom ≫ f ≫ s.inv) =
      e.toLinearMap.comp ((Linear.rightComp k W f).comp e.symm.toLinearMap) := by
    ext h
    change h ≫ s.hom ≫ f ≫ s.inv = (𝟙 W ≫ (𝟙 W ≫ (h ≫ s.hom)) ≫ f) ≫ s.inv
    simp
  exact (congrArg LinearMap.det he).trans (LinearMap.det_conj _ e)

variable [MonoidalCategory C] [BraidedCategory C]

/-- The hexagon relation on triple multiplicity spaces, the determinant identity
used before Theorem 8.18.1 in EGNO. No semisimplicity or twist is required. -/
theorem doubleBraiding_tensor_det (W X Y Z : C) :
    homDet k W (doubleBraiding (X ⊗ Y) Z).hom =
      homDet k W ((doubleBraiding X Z).hom ▷ Y) *
      homDet k W (X ◁ (doubleBraiding Y Z).hom) := by
  let p := α_ X Y Z
  let q := whiskerLeftIso X (β_ Y Z) ≪≫ (α_ X Z Y).symm
  let L := (doubleBraiding X Z).hom ▷ Y
  let R := X ◁ (doubleBraiding Y Z).hom
  have braid : (doubleBraiding (X ⊗ Y) Z).hom =
      p.hom ≫ ((q.hom ≫ L ≫ q.inv) ≫ R) ≫ p.inv := by
    simp [p, q, L, R, doubleBraiding, Category.assoc]
  rw [braid, homDet_conj, homDet_comp, homDet_conj]

end CatLib.Vafa
