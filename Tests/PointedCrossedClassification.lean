/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:22:31 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CrossedExtensionClassification

@[expose] public section

/-! # Pointed classification of braided crossed extensions, including degenerate bases -/

open CategoryTheory CatLib CatLib.CrossedBraiding
noncomputable section
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {B : Type (u+1)} [Category.{u} B] [BraidedFusionCategory k B]
  {G : Type (u+2)} [Group G] [Finite G]
local notation "P" => PicardModule.space k B

example : PathConnectedSpace (P).right ∧
    Nonempty (HomotopyGroup.Pi 1 (P).right (P).pt ≃* PicardClasses k B) ∧
    Nonempty (HomotopyGroup.Pi 2 (P).right (P).pt ≃* (Skeleton B)ˣ) ∧
    Nonempty (HomotopyGroup.Pi 3 (P).right (P).pt ≃* kˣ) ∧
    ∀ n, 4 ≤ n → Subsingleton (HomotopyGroup.Pi n (P).right (P).pt) :=
  ⟨PicardModule.pathConnected k B, PicardModule.fundamentalGroup k B,
    PicardModule.second k B, PicardModule.third k B, PicardModule.higher k B⟩

example : ∃ e : BraidedCrossedExtension.Classes k G B ≃
    PointedHomotopyClasses (nerveClassifyingSpace G) (P),
    ∀ (E : BraidedCrossedExtension k G B) c, e E.classOf = c ↔ BraidedCrossedExtension.IsClassifyingClass E c :=
  ⟨crossedExtensionClassification k G B, fun E => E.crossedExtensionClassification_eq_iff⟩

example (E D : BraidedCrossedExtension k G B) :
    (∃ J : CrossedEquivalence E.total.crossing D.total.crossing,
      MonoidallyIsomorphic (E.inclusion ⋙ J.equiv.toFunctor) D.inclusion) ↔
      ∃ c, E.IsClassifyingClass c ∧ D.IsClassifyingClass c :=
  E.isEquivalent_iff_common_class D

example (H : Type u) [Group H] [Finite H] :
    BraidedCrossedExtension.Classes k H B ≃
      PointedHomotopyClasses (nerveClassifyingSpace (ULift.{u+2} H)) (P) :=
  pointedPicardClassification k B MulEquiv.ulift

#print axioms CatLib.crossedExtensionClassification
#print axioms CatLib.BraidedCrossedExtension.crossedExtensionClassification_eq_iff
#print axioms CatLib.BraidedCrossedExtension.isEquivalent_iff_common_class
#print axioms CatLib.FusionGrading.ChargedExtension.Presents.equivalent_iff_related
#print axioms CatLib.PicardModule.fundamentalGroup
#print axioms CatLib.PicardModule.second
#print axioms CatLib.PicardModule.third
#print axioms CatLib.PicardModule.higher
