/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:50:49 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.HigherRotationPeriod
public import CatLib.FusionCategory.Center.AnnularTransferTensor

/-! # The order-preserving test on two homogeneous tensor powers -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Change the cut in the homogeneous word of length `a+b`, keeping its
ordered sequence of letters. -/
def wordAnnularTest (T : C) (a b : ℕ) :
    tensorPowerObject T a ⊗ tensorPowerObject T b ⟶ tensorPowerObject T b ⊗ tensorPowerObject T a :=
  (powerCut T a b (a+b) (by omega)).hom ≫ (powerCut T b a (a+b) (by omega)).inv

/-- The total length used to compare the cuts may be specified separately. -/
theorem wordAnnularTest_eq (T : C) (a b n : ℕ) (h : a+b=n) :
    wordAnnularTest T a b = (powerCut T a b n (by omega)).hom ≫ (powerCut T b a n (by omega)).inv := by
  subst n
  rfl

/-- Gluing two test strands and moving their combined cut gives the
same test as moving the two strands successively. -/
theorem wordAnnularTest_tensor (T : C) (a b m : ℕ) :
    let E := powerCut T a b (a+b) (by omega)
    E.hom ▷ tensorPowerObject T m ≫ wordAnnularTest T (a+b) m =
      annularTestTensor (wordAnnularTest T a m) (wordAnnularTest T b m) ≫ tensorPowerObject T m ◁ E.hom := by
  intro E
  let A := tensorPowerObject T a
  let B := tensorPowerObject T b
  let M := tensorPowerObject T m
  let n := a+b+m
  let G := powerCut T (a+b) m n (by dsimp only [n]; omega)
  let H := powerCut T m (a+b) n rfl
  let AM := powerCut T a m (a+m) (by omega)
  let MA := powerCut T m a (a+m) (by omega)
  let BM := powerCut T b m (b+m) (by omega)
  let MB := powerCut T m b (b+m) (by omega)
  let L := powerCut T a (b+m) n (by dsimp only [n]; omega)
  let R := powerCut T (a+m) b n (by dsimp only [n]; omega)
  have e₁ : E.hom ▷ M ≫ G.hom = (α_ A B M).hom ≫ A ◁ BM.hom ≫ L.hom :=
    powerCut_assoc T a b m _ _ n _ _ _ _
  have e₂ : AM.hom ▷ B ≫ R.hom = (α_ A M B).hom ≫ A ◁ MB.hom ≫ L.hom :=
    powerCut_assoc T a m b _ _ n _ _ _ _
  have e₃ : MA.hom ▷ B ≫ R.hom = (α_ M A B).hom ≫ M ◁ E.hom ≫ H.hom :=
    powerCut_assoc T m a b _ _ n _ _ _ _
  rw [wordAnnularTest_eq T (a+b) m n (by rfl),wordAnnularTest_eq T a m (a+m) rfl,
    wordAnnularTest_eq T b m (b+m) rfl]
  change E.hom ▷ M ≫ G.hom ≫ H.inv =
    annularTestTensor (AM.hom ≫ MA.inv) (BM.hom ≫ MB.inv) ≫ M ◁ E.hom
  apply (cancel_mono H.hom).mp
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,annularTestTensor,
    whiskerLeft_comp,comp_whiskerRight]
  rw [e₁, ← e₃, ← Category.assoc (MA.inv ▷ B), ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
    Category.id_comp, e₂, Iso.inv_hom_id_assoc, ← Category.assoc (A ◁ MB.inv),
    ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]

/-- The one-strand test can be cut at the two ends of the open word. -/
theorem wordAnnularTest_first (T : C) (m : ℕ) :
    let X := tensorPowerObject T 1
    let Y := tensorPowerObject T m
    let start := powerCut T 1 m (m+1) (by omega)
    let finish := powerCut T m 1 (m+1) (by omega)
    wordAnnularTest T 1 (m+1) = X ◁ finish.inv ≫ (α_ X Y X).inv ≫ start.hom ▷ X := by
  intro X Y start finish
  let G := powerCut T 1 (m+1) (m+2) (by omega)
  let H := powerCut T (m+1) 1 (m+2) (by omega)
  have eq : start.hom ▷ X ≫ H.hom = (α_ X Y X).hom ≫ X ◁ finish.hom ≫ G.hom :=
    powerCut_assoc T 1 m 1 (m+1) (m+1) (m+2) _ _ _ _
  rw [wordAnnularTest_eq T 1 (m+1) (m+2) (by omega)]
  change G.hom ≫ H.inv = _
  apply (cancel_mono H.hom).mp
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,eq,Iso.inv_hom_id_assoc,
    ← whiskerLeft_comp_assoc,Iso.inv_hom_id,whiskerLeft_id,Category.id_comp]

end CatLib.FusionCenter
