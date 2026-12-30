/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:08:49 +08:00
-/
module

public import CatLib.Classification.RankFive.KleinQuotient
public import CatLib.Classification.RankFive.NearGroupTwenty.Descent
public import CatLib.Models.FiniteGroupRepresentations.PointedDual

/-! # The Klein four maximal near-group table has no categorification

The proof works over the complex numbers, without assuming a braiding
or a chosen pivotal structure.
-/

@[expose] public section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory FusionCenter NearGroupTwenty
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

noncomputable section
namespace KleinTwenty
open FiniteGroupRepresentations

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C}
    (h : categoryTable ℂ e = Integral.Residual.klein20.record.rule)
include h

theorem square (Y : C) (hy : IsTensorInvertible Y) : Nonempty (Y ⊗ Y ≅ 𝟙_ C) := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  let := hy.simple
  obtain ⟨i,hi⟩ := e.surjective (SimpleClass.of Y)
  let d : (e i).rep ≅ Y := eqToIso (congrArg SimpleClass.rep hi) ≪≫ SimpleClass.repOfIso _
  have f : e i = fusionDualClass ℂ (e i) := (klein_laws.simple_labels ℂ e h).2 i
  let v := fusionDualClassRepIso ℂ (e i)
  let w : (e i).rep ≅ (e i).repᘁ := eqToIso (congrArg SimpleClass.rep f) ≪≫ v
  obtain ⟨_,_⟩ := (hy.of_iso d.symm).pairing_isIso ((e i).repᘁ : C)
  exact ⟨(d.symm ⊗ᵢ (d.symm ≪≫ w)) ≪≫ (asIso (η_ (e i).rep ((e i).repᘁ : C))).symm⟩

theorem involutive {H : Type} [Group H] [Fintype H]
    (F : FDRep ℂ H ⥤ C) [F.Monoidal] [F.Full] [F.Faithful]
    (pt : IsPointedTensorCategory (C := FDRep ℂ H)) (g : H) : g * g = 1 := by
  obtain ⟨_,⟨v⟩⟩ := pointed_dual H pt
  obtain ⟨x,rfl⟩ := v.surjective g
  let Y := PointedBraiding.rep x
  obtain ⟨i⟩ := square h (F.obj Y) ((PointedBraiding.invertible x).map F)
  let r : Y ⊗ Y ≅ 𝟙_ (FDRep ℂ H) := F.preimageIso
    ((Functor.Monoidal.μIso F Y Y).symm ≪≫ i ≪≫ Functor.Monoidal.εIso F)
  have sq : x * x = 1 := by
    apply Units.ext
    change x.val * x.val = toSkeleton (𝟙_ (FDRep ℂ H))
    simpa only [Units.val_mul,Y,PointedBraiding.rep,Skeleton.toSkeleton_tensorObj,
      toSkeleton_fromSkeleton_obj] using toSkeleton_eq_toSkeleton_iff.mpr ⟨r⟩
  rw [← map_mul,sq,map_one]

end KleinTwenty
end

theorem no_klein20 {C : Type*} [Category* C] [FusionCategory ℂ C]
    (e : Fin 5 ≃ SimpleClass C)
    (h : categoryTable ℂ e = Integral.Residual.klein20.record.rule) : False := by
  let := Fintype.ofEquiv (Fin 5) e
  have maximal : IsRule (categoryTable ℂ e) := Or.inl h
  obtain ⟨H,g,f,card,pt,J,br,add,lin,full,faith⟩ := central_group maximal
  have invol := KleinTwenty.involutive h (J ⋙ Center.forget C) pt
  obtain ⟨D,cat,fus,act,tact,_,size,E,_,⟨mon⟩⟩ :=
    Deequivariantization.pointed_quotient_of_prime_index (by decide : Nat.Prime 5)
      (by rw [total maximal,card];norm_num) J
  exact no_klein_quotient (rank e) (unitOrder maximal) invol size E

end CatLib.RankFive
