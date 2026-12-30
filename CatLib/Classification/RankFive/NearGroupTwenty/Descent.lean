/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:08:39 +08:00
-/
module

public import CatLib.Classification.RankFive.NearGroupTwenty.Central
public import CatLib.FusionCategory.Grading.PointedEmbedding
public import CatLib.TensorCategory.Deequivariantization.PrimeQuotient

/-! # The canonical pointed central embedding of order four

For either maximal near-group table the four central lines recover a
full central copy of a pointed representation category. Its index is
five, so it admits a prime pointed quotient.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.NearGroupTwenty
open CategoryTheory MonoidalCategory ClosedSimpleClasses FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5000

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : IsRule (categoryTable ℂ e))

local notation "I" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "X" => e 4
local notation "P" => invertibles ℂ C
local notation "L" => SimpleClass (Center C)
local notation "Z" => invertibles ℂ (Center C)
open Deequivariantization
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
    exact (diagonal h).lift_injective (e:=e) rfl i.property j.property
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

theorem central_group :
    ∃ (H : Type) (_ : Group H) (_ : Fintype H),
      Nat.card H = 4 ∧ IsPointedTensorCategory (C := FDRep ℂ H) ∧
      ∃ (J : FDRep ℂ H ⥤ Center C) (_ : J.Braided), J.Additive ∧ J.Linear ℂ ∧
        (J ⋙ Center.forget C).Full ∧ (J ⋙ Center.forget C).Faithful := by
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨H,g,f,card,pt,embed⟩ := pointed_embedding (tannakian h)
    ((diagonal h).pointed_forget_full (e:=e) rfl)
  exact ⟨H,g,f,by exact_mod_cast card.trans (mass h),pt,embed⟩

end CatLib.RankFive.NearGroupTwenty
