/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:57:45 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.CyclicParameters
public import CatLib.Models.TambaraYamagami.CatalogBraidings
public import CatLib.Models.TambaraYamagami.CatalogForgetful

/-! # The rank-four and rank-five cyclic Tambara–Yamagami rows

For either order all changes of generators have square one, so the two
units and two scalar signs give four different tensor categories. None
of them admits a braiding. -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami
open CatalogRow FusionTable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Cyclic
variable {n : ℕ} [NeZero n] {m : ℕ} {t : FusionTable m} {u d} {h : t.Laws u d}
    (R : CatalogRow (ZMod n) h) (sq : ∀ z : (ZMod n)ˣ, z^2=1)

/-- Every class is represented by the actual graded model of the indicated
unit and sign, and the parameters may be read off its equivalence class. -/
def classes (sq : ∀ z : (ZMod n)ˣ, z^2=1) :
    TensorClass h ≃ (ZMod n)ˣ × ℤˣ :=
  R.tensorClasses.trans (Equiv.ofBijective _ (classes_bijective sq)).symm

@[simp] theorem classes_model (z : (ZMod n)ˣ × ℤˣ) :
    classes R sq (Quotient.mk _ (R.tensorModel (data z))) = z := by
  apply (Equiv.ofBijective _ (classes_bijective sq)).injective
  rw [classes,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact R.tensorInvariant_model (data z)

theorem existsUnique_tensor (P : Realization ℂ h) (sq : ∀ z : (ZMod n)ˣ, z^2=1) :
    ∃! z : (ZMod n)ˣ × ℤˣ,
      TensorCategory.IsTensorEquivalent ℂ P.C (R.tensorModel (data z)).C :=
  R.existsUnique_tensor P data (classes_bijective sq)

end Cyclic

local notation "T₃" => RankFour.Model.table_laws RankFour.Model.tambaraYamagamiC3
local notation "T₄" => RankFive.table_laws RankFive.Model.tyC4

def cyclicThreeClasses : TensorClass T₃ ≃ (ZMod 3)ˣ × ℤˣ :=
  Cyclic.classes cyclicThreeRow (by decide)

def cyclicFourClasses : TensorClass T₄ ≃ (ZMod 4)ˣ × ℤˣ :=
  Cyclic.classes cyclicFourRow (by decide)

theorem cyclicThree_card_classes :
    Nat.card (TensorClass T₃) = 4 ∧ Nat.card (BraidedClass T₃) = 0 ∧
      Nat.card (RibbonClass T₃) = 0 := by
  let : IsEmpty (BraidedRealization.{1,0} ℂ T₃) := cyclicThree_no_braided
  let : IsEmpty (RibbonRealization.{1,0} ℂ T₃) := cyclicThree_no_ribbon
  refine ⟨?_,by simp [BraidedClass],by simp [RibbonClass]⟩
  rw [Nat.card_congr cyclicThreeClasses,Nat.card_eq_fintype_card]
  decide

theorem cyclicFour_card_classes :
    Nat.card (TensorClass T₄) = 4 ∧ Nat.card (BraidedClass T₄) = 0 ∧
      Nat.card (RibbonClass T₄) = 0 := by
  let : IsEmpty (BraidedRealization.{1,0} ℂ T₄) := cyclicFour_no_braided
  let : IsEmpty (RibbonRealization.{1,0} ℂ T₄) := cyclicFour_no_ribbon
  refine ⟨?_,by simp [BraidedClass],by simp [RibbonClass]⟩
  rw [Nat.card_congr cyclicFourClasses,Nat.card_eq_fintype_card]
  decide

end CatLib.TambaraYamagami
