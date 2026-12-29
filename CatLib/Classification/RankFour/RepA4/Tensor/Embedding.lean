/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:05:12 +08:00
-/
module

public import CatLib.Classification.RankFour.RepA4.Tensor.Stabilizer
public import CatLib.TensorCategory.Deequivariantization.Fusion

/-! # Central representation embedding of a cyclic group of order three

No braiding on the ambient category is used. The full embedding into
the center remains fully faithful after forgetting the half-braiding,
and its underlying image contains exactly the pointed subcategory.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepA4
open CategoryTheory MonoidalCategory Finset FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "T" => RankFour.Model.repA4.table
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center BraidedFusionCategory.ofExisting
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 4 ≃ SimpleClass C} (h : categoryTable ℂ e = T)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
open ClosedSimpleClasses FiniteGroupRepresentations
attribute [local instance] ClosedSimpleClasses.fusionCategory
set_option maxRecDepth 4000
set_option quotPrecheck false
local notation "P" => invertibles ℂ (Center C)
include h

theorem central_representation :
    ∃ (J : FDRep ℂ Three ⥤ Center C) (_ : J.Braided) (_ : J.Additive) (_ : J.Linear ℂ)
      (_ : (J ⋙ Center.forget C).Full) (_ : (J ⋙ Center.forget C).Faithful),
      (J ⋙ Center.forget C).essImage = pointedSubcategory := by
  let := SimpleClass.fintype ℂ C
  let := SimpleClass.fintype ℂ (Center C)
  let := (P).inheritedSymmetry (central_pointed_symmetric h)
  have tan := ((P).tannakian_iff (central_pointed_symmetric h)).mp (central_pointed_tannakian h)
  obtain ⟨H,gr,fin,⟨E⟩⟩ := (isTannakian_iff_exists_fdRep ℂ (P).Category).mp tan
  let : NeZero (Nat.card H : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let := symmetricFusionStructure ℂ H
  have card : Nat.card H = Nat.card Three := by
    have d := (fusionGlobalFPDim_equivalence ℂ E.equiv).trans
      (FiniteGroupRepresentations.globalFPDim ℂ H)
    rw [natCard_three]
    have m : (Nat.card H : ℝ) = 3 := d.symm.trans (central_pointed_mass h)
    exact_mod_cast m
  let : Fact (Nat.card Three).Prime := ⟨prime⟩
  let W := (braidedRestriction ℂ (mulEquivOfPrimeCardEq card rfl : H ≃* Three)).trans E.symm
  let J := W.equiv.functor ⋙ (P).property.ι
  let F := (P).property.ι ⋙ Center.forget C
  let : F.Full := pointed_forget_full h
  let ff := Functor.FullyFaithful.ofFullyFaithful F
  refine ⟨J,inferInstance,inferInstance,inferInstance,
    inferInstanceAs (W.equiv.functor ⋙ F).Full,inferInstance,?_⟩
  rw [← invertibles_property ℂ C,← pointed_forget_image h ff]
  funext X
  apply propext
  rw [FusionImage.property]
  constructor
  · rintro ⟨V,⟨i⟩⟩
    exact ⟨W.equiv.functor.obj V,⟨i⟩⟩
  rintro ⟨Y,⟨i⟩⟩
  exact ⟨W.equiv.inverse.obj Y,⟨F.mapIso (W.equiv.counitIso.app Y) ≪≫ i⟩⟩

end CatLib.RankFour.RepA4
