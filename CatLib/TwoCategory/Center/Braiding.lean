/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:05:37 +08:00
-/
module

public import CatLib.TwoCategory.Center.Hexagon
public import CatLib.TwoCategory.Gray.Braided.Basic

/-! # Coherent braiding of the scalar Drinfeld center

The four equations reduce respectively to the cocycle pentagon, the
strict second hexagon, additivity, and the commutator formula. In the
Breen equation it is essential to retain the inverse of the R-cell.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.HigherCenter
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false

variable {G K : Type*} [Group G] [AddCommGroup K]
local notation "C" => Z₁ G K
local notation "T" => gray (I := Unit) (G := G) (K := K) (L := Central (MonoidHom.id G))
local notation "Ω" => Central (MonoidHom.id G)
open Gray Gray.Crossing.Hexagons
set_option maxHeartbeats 1400000

theorem trans_value {x y : C} {f g h : x ⟶ y} (i : f ≅ g) (j : g ≅ h) :
    (i ≪≫ j).hom.app () = i.hom.app () + j.hom.app () := rfl

theorem eq_value {x y : C} {f g : x ⟶ y} (e : f = g) :
    (eqToIso e).hom.app () = 0 := by
  subst g
  rfl

private theorem inter_value {x y z w : C} (f : x ⟶ y) (g : z ⟶ w) :
    ((T).interchanger f g).hom.app () = 0 := by
  unfold MonoidStructure.interchanger
  simp only [trans_value, eq_value]
  change (0 : K) + (0 + 0) = 0
  simp

/-- The two Yang–Baxter pastings agree, and so do all three
four-object decompositions of the braiding. -/
theorem coherent : (hexagons (G := G) (K := K)).Coherent where
  right X Y Z W := by
    apply Iso.ext
    apply Change.ext
    funext i
    cases i
    unfold splitLast splitFirst
    simp only [id_eq, trans_value, rebase_value]
    change X.cell () () () (Y.label.val * Z.label.val) W.label.val +
      (X.cell () () () Y.label.val Z.label.val + 0) =
        X.cell () () () Y.label.val (Z.label.val * W.label.val) +
          (0 + X.cell () () () Z.label.val W.label.val)
    linear_combination (norm := abel) X.pentagon () () () () Y.label.val Z.label.val W.label.val
  left X Y Z W := by
    apply Iso.ext
    apply Change.ext
    funext i
    cases i
    unfold underLast underFirst
    simp only [id_eq, trans_value, rebase_value]
    rfl
  mixed X Y Z W := by
    apply Iso.ext
    apply Change.ext
    funext i
    cases i
    unfold mixedExchange mixedR mixedS
    simp only [id_eq, trans_value, rebase_value]
    change (X.cell () () () Z.label.val W.label.val + Y.cell () () () Z.label.val W.label.val) +
      ((0 + 0) + (0 + 0)) +
      ((T).interchanger (cross X Z) (cross Y W)).hom.app () =
        0 + ((0 + Y.cell () () () Z.label.val W.label.val) +
          (X.cell () () () Z.label.val W.label.val + 0))
    rw [inter_value]
    abel
  breen X Y Z := by
    apply Iso.ext
    apply Change.ext
    funext i
    cases i
    unfold yangBaxterR yangBaxterS
    simp only [id_eq, rebase_value]
    change -X.cell () () () Y.label.val Z.label.val +
      (-0 + X.cell () () () Z.label.val Y.label.val) =
        0 + (commutator X Y.label Z.label.val + 0)
    unfold commutator
    abel

/-- Braided structure on the center with group labels and scalar 2-cells. -/
def braiding : Gray.Braiding T where
  crossing := crossing
  hex := hexagons
  coherent := coherent

private theorem identity_of_zero {x y : C} {f g : x ⟶ y} (i : f ≅ g)
    (h : i.hom.app () = 0) : IsIdentity i := by
  refine ⟨gauge_eq i.hom, Iso.ext (Change.ext ?_)⟩
  funext j
  cases j
  exact h.trans (Change.transport (gauge_eq i.hom) ()).symm

/-- All unit comparisons are identities. -/
theorem normalized : (braiding (G := G) (K := K)).UnitNormalized where
  left X := by
    apply Gauge.ext
    funext i j a
    cases i
    cases j
    exact (sub_self (0 : K)).trans (cmp_eqToHom _ _).symm
  right X := by
    apply Gauge.ext
    funext i j a
    cases i
    cases j
    refine Eq.trans ?_ (cmp_eqToHom _ a).symm
    change X.cell () () () a 1 - X.cell () () () 1 a = 0
    rw [X.right, X.left, sub_self]
  R₁ _ _ := identity_of_zero _ rfl
  R₂ X _ := identity_of_zero _ (X.left _ _ _)
  R₃ X _ := identity_of_zero _ (X.right _ _ _)
  S₁ _ _ := identity_of_zero _ rfl
  S₂ _ _ := identity_of_zero _ rfl
  S₃ _ _ := identity_of_zero _ rfl

end CatLib.TwoCategory.HigherCenter
