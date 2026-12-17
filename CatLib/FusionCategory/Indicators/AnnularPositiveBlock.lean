/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:56:04 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.AnnularOppositeCut
public import CatLib.FusionCategory.Indicators.AnnularWordTest

/-! # Positive winding as an opposite annular cut on a tensor word -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Moving a cut of length m inside an n-letter word, when m ≤ n,
amounts to moving its initial block to the end. -/
theorem wordAnnularTest_block (T : C) (m a l : ℕ) (len : m+a=l) :
    let V := tensorPowerObject T m
    let A := tensorPowerObject T a
    let head := powerCut T m a l (by omega)
    let tail := powerCut T a m l (by omega)
    wordAnnularTest T l m = head.inv ▷ V ≫ (α_ V A V).hom ≫ V ◁ tail.hom := by
  intro V A head tail
  let G := powerCut T l m (l+m) (by omega)
  let H := powerCut T m l (l+m) (by omega)
  have eq : head.hom ▷ V ≫ G.hom = (α_ V A V).hom ≫ V ◁ tail.hom ≫ H.hom :=
    powerCut_assoc T m a m l l (l+m) _ _ _ _
  change G.hom ≫ H.inv = _
  apply (cancel_mono H.hom).mp
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,←eq,
    ←comp_whiskerRight_assoc,Iso.inv_hom_id,id_whiskerRight,Category.id_comp]

variable [RigidCategory C] (p : PivotalStructure C)

/-- Closing a test which moves a cut past one block acts by central rotation of that block. -/
theorem annularTransferLeft_rebracket {S V A : C} (head : S ⟶ V ⊗ A) (tail : A ⊗ V ⟶ S)
    (Z : Center C) (f : Z.1 ⟶ S) :
    annularTransferLeft p (head ▷ V ≫ (α_ V A V).hom ≫ V ◁ tail) Z f =
      centralRotate Z p V A (f ≫ head) ≫ tail := by
  let D := (Vᘁ : C)
  let cap := ε_ V D
  calc
    _ = 𝟙 Z.1 ⊗≫ Z.1 ◁ rotationCup p V ⊗≫ (Z.2.β D).hom ▷ V ⊗≫ (D ◁ (f ≫ head)) ▷ V ⊗≫
        ((D ⊗ V) ◁ tail ≫ cap ▷ S) ⊗≫ 𝟙 S := by dsimp only [annularTransferLeft,D,cap]; monoidal
    _ = _ := by rw [whisker_exchange]; dsimp only [centralRotate,centralRotateWith,D,cap]; monoidal

/-- A positive winding that fits inside the word is a power of ordinary
generalized rotation. The winding can equal the full length. -/
theorem annularTransferLeft_word (T : C) (m l : ℕ) (le : m≤l)
    (Z : Center C) (f : Z.1 ⟶ tensorPowerObject T (l+1)) :
    annularTransferLeft p (wordAnnularTest T (l+1) (m+1)) Z f =
      (generalizedRotation Z p T l)^[m+1] f := by
  rw [wordAnnularTest_block T (m+1) (l-m) (l+1) (by omega),annularTransferLeft_rebracket]
  have h := (centralWordRotation Z p).iterate_eq_block T l m le f
  exact h.symm

section Fusion
variable [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [IsFusionCategory ℂ C]
    [RigidCategory (Center C)] (r : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p r.toBraidingTwist)

/-- In positive degree the opposite annular transfer on a block is the
corresponding positive power of the genuine rotation operator. -/
theorem annularTransferLeftLinear_word (T : C) (m l : ℕ) (le : m≤l) (Z : Center C) :
    annularTransferLeftLinear p (wordAnnularTest T (l+1) (m+1)) Z =
      (centralRotationUnit p r ht T Z l).val ^ (m+1) := by
  rw [centralRotationUnit_val]
  ext f
  rw [Module.End.pow_apply]
  exact annularTransferLeft_word p T m l le Z f

end Fusion
end CatLib.FusionCenter
