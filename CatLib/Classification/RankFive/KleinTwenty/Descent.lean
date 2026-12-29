/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:08:39 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.PointedEquivalence
public import CatLib.Classification.RankFive.KleinQuotient
public import CatLib.Classification.RankFive.KleinTwenty.Central
public import CatLib.FusionCategory.Grading.PrimePowerTransfer
public import CatLib.Models.FiniteGroupRepresentations.PointedDual
public import CatLib.TensorCategory.Deequivariantization.Fusion
public import CatLib.TensorCategory.Equivariantization.Dimension

/-! # De-equivariantization of the hypothetical Klein table

Full faithfulness on central lines identifies their Tannakian group
as an elementary abelian group of order four. Its quotient is pointed
of order five, where the required action on nonidentity lines cannot
be transitive.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.KleinTwenty
open CategoryTheory MonoidalCategory ClosedSimpleClasses FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5000

local notation "T" => Integral.Residual.klein20.record.rule
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = T)

local notation "I" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "X" => e 4
local notation "P" => invertibles ℂ C
local notation "L" => SimpleClass (Center C)
local notation "Z" => invertibles ℂ (Center C)
open Deequivariantization FiniteGroupRepresentations
attribute [local instance] ClosedSimpleClasses.fusionCategory

variable [Fintype (SimpleClass C)]
include h

variable [Fintype (SimpleClass (Center C))] in
theorem mass : (Z).fpDim = 4 := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  have inv (j : (Z).Label) : IsTensorInvertible j.val.rep.1 :=
    IsTensorInvertible.map j.property (Center.forget C)
  let (j : (Z).Label) : Simple j.val.rep.1 := (inv j).simple
  let f : (Z).Label → (P).Label := fun j =>
    ⟨SimpleClass.of j.val.rep.1,(inv j).of_iso (SimpleClass.repOfIso _).symm⟩
  have inj : Function.Injective f := by
    intro i j eq
    apply Subtype.ext
    exact diagonal.lift_injective h i.property j.property
      ((SimpleClass.repOfIso _).symm ≪≫
        eqToIso (congrArg (fun a : (P).Label => a.val.rep) eq) ≪≫ SimpleClass.repOfIso _)
  have sur : Function.Surjective f := by
    obtain ⟨_,_,_,b,_,zero,hb⟩ := negative h
    intro g
    obtain ⟨j,hj,⟨w⟩⟩ := lift h hb zero g.val ((line_iff h g.val).mp g.property)
    let c : (Z).Label := ⟨j,hj⟩
    exact ⟨c,Subtype.ext (SimpleClass.eq_of_iso (SimpleClass.repOfIso c.val.rep.1 ≪≫ w))⟩
  have eq := Fintype.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)
  rw [pointed_order (C := C),unitOrder h] at eq
  rw [fpDim_eq_card_of_invertible ℂ _ (fun _ hi => hi),← Fintype.card_subtype,eq]
  norm_num

omit [Fintype I] in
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

theorem exclude_quotient {H : Type} [Group H] [Fintype H] (card : Nat.card H = 4)
    (pt : IsPointedTensorCategory (C := FDRep ℂ H))
    (J : FDRep ℂ H ⥤ Center C) [J.Braided] [J.Additive] [J.Linear ℂ]
    [(J ⋙ Center.forget C).Full] [(J ⋙ Center.forget C).Faithful] : False := by
  have invol := involutive h (J ⋙ Center.forget C) pt
  let D := Modules (J ⋙ Center.forget C)
  let := moduleFusion J
  let := moduleTensor J
  let := action (J ⋙ Center.forget C)
  let := tensorAction J
  let : NeZero (Fintype.card H : ℂ) := ⟨by exact_mod_cast Fintype.card_ne_zero⟩
  let E := centralRecovery J
  let : E.functor.Linear ℂ := ⟨fun f r => EquivariantObject.Hom.ext (Monad.Algebra.Hom.ext
    (MonoidalLinear.smul_whiskerRight r f (algebra (J ⋙ Center.forget C)).X))⟩
  let : E.functor.Additive := ⟨EquivariantObject.Hom.ext (Monad.Algebra.Hom.ext
    (MonoidalPreadditive.add_whiskerRight _ _))⟩
  let : E.functor.Monoidal := centralRecoveryMonoidal J
  have d : fusionGlobalFPDim (C := D) ℂ = ((5 : ℕ) : ℝ) := by
    have eq : fusionGlobalFPDim (C := C) ℂ = fusionGlobalFPDim (C := EquivariantObject H D) ℂ :=
      fusionGlobalFPDim_equivalence ℂ E
    rw [total h,EquivariantObject.globalFPDim,← Nat.card_eq_fintype_card,card] at eq
    push_cast at eq ⊢
    linarith
  let := SimpleClass.fintype ℂ D
  have pointed := FusionGrading.pointed_of_prime_globalFPDim_of_charZero ℂ (by decide : Nat.Prime 5) d
  have dim : Nat.card (Skeleton D)ˣ = 5 := by
    exact_mod_cast ((pointed_iff_card_units ℂ).mp pointed).trans d
  exact RankFive.no_klein_quotient (rank e) (unitOrder h) invol dim E

theorem exclude : False := by
  let := SimpleClass.fintype ℂ (Center C)
  have tan := tannakian h
  let := (Z).inheritedSymmetry tan.1
  obtain ⟨H,group,finite,⟨E⟩⟩ := (isTannakian_iff_exists_fdRep ℂ (Z).Category).mp
    (((Z).tannakian_iff tan.1).mp tan)
  let := Fintype.ofFinite H
  let : NeZero (Nat.card H : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  let := symmetricFusionStructure ℂ H
  have card : Nat.card H = 4 := by
    have eq := (fusionGlobalFPDim_equivalence ℂ E.equiv).trans
      (FiniteGroupRepresentations.globalFPDim ℂ H)
    exact_mod_cast eq.symm.trans (mass h)
  have pt := (pointed_iff_of_monoidal_equivalence E.equiv).mp
    (invertibles_pointed ℂ (Center C))
  let J := E.symm.equiv.functor ⋙ (Z).property.ι
  let := diagonal.pointed_forget_full h
  let : (J ⋙ Center.forget C).Full :=
    inferInstanceAs (E.symm.equiv.functor ⋙ ((Z).property.ι ⋙ Center.forget C)).Full
  exact exclude_quotient h card pt J

end CatLib.RankFive.KleinTwenty
