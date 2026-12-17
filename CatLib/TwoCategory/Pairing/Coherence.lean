/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:00:49 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Braided.Basic
public import CatLib.TwoCategory.Pairing.Braided

/-! # Coherent normalized pointed braiding -/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pairing
open CategoryTheory Gray Gray.Crossing.Hexagons
variable {A P : Type*} [AddCommGroup A] [AddCommGroup P] (χ : Table A P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

omit [AddCommGroup A] in
private theorem trans_coeff {x y : Surface A P} {f g h : x ⟶ y} (i : f ≅ g) (j : g ≅ h) :
    (i ≪≫ j).hom.coeff = i.hom.coeff * j.hom.coeff := rfl

omit [AddCommGroup A] in
private theorem eq_coeff {x y : Surface A P} {f g : x ⟶ y} (e : f = g) :
    (eqToIso e).hom.coeff = 1 := by
  subst g
  rfl

private theorem inter_coeff {x y z w : Surface A P} (f : x ⟶ y) (g : z ⟶ w) :
    ((gray A P).interchanger f g).hom.coeff = 1 := by
  unfold MonoidStructure.interchanger
  simp only [trans_coeff, eq_coeff]
  change (1 : ℂ) * (1 * 1) = 1
  simp

/-- All rebracketings have coefficient one. The Breen comparison
uses the value of the crossing character on the zero particle. -/
theorem coherent : (hexagons χ).Coherent where
  right X Y Z W := by
    apply Iso.ext
    apply Cell.ext
    unfold splitLast splitFirst
    simp only [id_eq, trans_coeff, rebase_coeff]
    rfl
  left X Y Z W := by
    apply Iso.ext
    apply Cell.ext
    unfold underLast underFirst
    simp only [id_eq, trans_coeff, rebase_coeff]
    rfl
  mixed X Y Z W := by
    apply Iso.ext
    apply Cell.ext
    unfold mixedExchange mixedR mixedS
    simp only [id_eq, trans_coeff, rebase_coeff]
    change (1 : ℂ) * ((1 * 1) * (1 * 1)) *
      ((gray A P).interchanger ((positive χ).atPair X Z) ((positive χ).atPair Y W)).hom.coeff =
      1 * ((1 * 1) * (1 * 1))
    rw [inter_coeff, mul_one]
  breen X Y Z := by
    apply Iso.ext
    apply Cell.ext
    unfold yangBaxterR yangBaxterS
    simp only [id_eq, rebase_coeff]
    change 1 * ((χ X.label 0)⁻¹ * 1) = 1 * (χ (X.label + Y.label) 0 * 1)
    simp

/-- Every bicharacter yields a braiding on the pointed Gray monoid. -/
def braiding : Gray.Braiding (gray A P) where
  crossing := equivalence χ
  hex := hexagons χ
  coherent := coherent χ

theorem normalized : (braiding χ).UnitNormalized where
  left _ := Wire.ext (label_eqToHom _).symm
  right _ := Wire.ext (label_eqToHom _).symm
  R₁ _ _ := ⟨_, identify_eqToIso _⟩
  R₂ _ _ := ⟨_, identify_eqToIso _⟩
  R₃ _ _ := ⟨_, identify_eqToIso _⟩
  S₁ _ _ := ⟨_, identify_eqToIso _⟩
  S₂ _ _ := ⟨_, identify_eqToIso _⟩
  S₃ _ _ := ⟨_, identify_eqToIso _⟩

end CatLib.TwoCategory.Pairing
