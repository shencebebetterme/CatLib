/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:53:50 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.AnnularBlockRotation
public import CatLib.FusionCategory.Indicators.AnnularWordTest

/-! # Annular word transfer realizes every inverse winding -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C]
    [RigidCategory (Center C)] (p : PivotalStructure C) (r : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p r.toBraidingTwist)

/-- Closing one test strand moves the trailing letter of the homogeneous
word to its beginning. -/
theorem annularTransfer_word_one (T : C) (m : ℕ) (B : Center C) :
    annularTransferLinear ℂ p (wordAnnularTest T 1 (m+1)) B =
      (centralRotationUnit p r ht T B m).inv := by
  let R := centralRotationUnit p r ht T B m
  let X := tensorPowerObject T 1
  let Y := tensorPowerObject T m
  let start := powerCut T 1 m (m+1) (by omega)
  let finish := powerCut T m 1 (m+1) (by omega)
  have val : R.val = generalizedRotationLinear ℂ B p T m := centralRotationUnit_val p r ht T B m
  ext f
  let z := annularTransfer p (wordAnnularTest T 1 (m+1)) B f
  have eq : z = (centralBlockEquiv B p X Y).symm (f ≫ finish.inv) ≫ start.hom := by
    dsimp only [z,annularTransfer]
    rw [wordAnnularTest_first,centralBlockEquiv_symm_apply, ← pivotalRightClosure_postcomp]
    congr 1
    simp only [whiskerLeft_comp,Category.assoc]
    rfl
  have inv : R.val z = f := by
    rw [val]
    change centralRotate B p X Y (z ≫ start.inv) ≫ finish.hom = f
    rw [eq,Category.assoc,Iso.hom_inv_id,Category.comp_id,←centralBlockEquiv_apply,
      Equiv.apply_symm_apply,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  change z = R.inv f
  rw [← inv]
  change z = ((R.inv * R.val) : Module.End ℂ _) z
  rw [R.inv_val]
  rfl

omit [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [RigidCategory (Center C)] in
/-- Passing two blocks of test strands around the open word composes their
transfers. -/
theorem annularTransfer_word_add (T : C) (a b m : ℕ) (B : Center C) (f : B.1 ⟶ tensorPowerObject T m) :
    annularTransfer p (wordAnnularTest T (a+b) m) B f =
      annularTransfer p (wordAnnularTest T a m) B (annularTransfer p (wordAnnularTest T b m) B f) := by
  let E := powerCut T a b (a+b) (by omega)
  rw [← annularTransfer_tensor]
  exact (annularTransfer_iso p E _ _ (wordAnnularTest_tensor T a b m) B f).symm

/-- The transfer between two homogeneous tensor powers in either order is the
stated power of the inverse rotation, including windings exceeding the degree. -/
theorem annularTransfer_word_pow (T : C) (m l : ℕ) (B : Center C) :
    annularTransferLinear ℂ p (wordAnnularTest T (l+1) (m+1)) B =
      (centralRotationUnit p r ht T B m).inv ^ (l+1) := by
  induction l with
  | zero => simpa using annularTransfer_word_one p r ht T m B
  | succ l ih =>
    rw [pow_succ']
    ext f
    change annularTransfer p (wordAnnularTest T ((l+1)+1) (m+1)) B f = _
    rw [Nat.add_comm (l+1) 1, annularTransfer_word_add]
    change (annularTransferLinear ℂ p (wordAnnularTest T 1 (m+1)) B)
      ((annularTransferLinear ℂ p (wordAnnularTest T (l+1) (m+1)) B) f) = _
    rw [annularTransfer_word_one p r ht, ih]
    rfl

end CatLib.FusionCenter
