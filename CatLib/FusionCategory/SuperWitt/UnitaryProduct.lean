/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:40:15 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.CommonCenter
public import CatLib.FusionCategory.SuperWitt.UnitaryCenter
public import CatLib.FusionCategory.Unitarity.CentralizingPair

/-! # Relative products and unitary common relative centers

A product over super vector spaces is unitarizable exactly when both
factors are. For two such factors the super-Witt relation is realized
by a pair of complementary embeddings in a relative center on a unitary
fusion category.
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory GradedHilbert
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {X Y Z : Model ℂ}

theorem Product.unitaryModel_iff (p : Product X Y Z) :
    Nonempty (UnitaryModel Z.C) ↔ Nonempty (UnitaryModel X.C) ∧ Nonempty (UnitaryModel Y.C) := by
  let := SimpleClass.fintype ℂ Z.C
  exact FusionImage.unitaryModel_iff_of_generating_pair p.left.F p.right.F p.left.ff p.right.ff
    p.generate p.centralizes

theorem Product.isUnitaryRelativeCenter_iff (p : Product X Y.reverse Z) :
    IsUnitaryRelativeCenter Z ↔ (Nonempty (UnitaryModel X.C) ∧ Nonempty (UnitaryModel Y.C)) ∧
      classOf X = classOf Y := by
  rw [SuperWitt.isUnitaryRelativeCenter_iff, p.unitaryModel_iff, p.zero_iff_class_eq]

theorem class_eq_iff_unitary_commonRelativeCenter
    (hx : Nonempty (UnitaryModel X.C)) (hy : Nonempty (UnitaryModel Y.C)) :
    classOf X = classOf Y ↔
      ∃ (B : Type 1) (_ : Category.{0} B) (_ : UFC B) (T : Over ℂ B),
        Nonempty (Product X Y.reverse T.center) := by
  constructor
  · intro h
    obtain ⟨Z,⟨p⟩⟩ := exists_product X Y.reverse
    obtain ⟨B,c,f,T,⟨e⟩⟩ := p.isUnitaryRelativeCenter_iff.mpr ⟨⟨hx,hy⟩,h⟩
    exact ⟨B,c,f,T,p.transport (W := T.center) e⟩
  · rintro ⟨B,c,f,T,p⟩
    exact (class_eq_iff_commonRelativeCenter X Y).mpr ⟨B,c,inferInstance,T,p⟩

end CatLib.SuperWitt
