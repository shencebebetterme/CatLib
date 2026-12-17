/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:45:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ExteriorPower
public import CatLib.FusionCategory.Frobenius.BraidRetract
public import CatLib.FusionCategory.Frobenius.TensorSemisimple
public import CatLib.FusionCategory.Frobenius.ExteriorBlock
public import CatLib.CategoryTheory.Abelian.DelignePresentation

/-! # Semisimple braid representations pass to the Deligne product -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DiskMap
open CategoryTheory MonoidalCategory Limits ArtinBraid BraidPadding DeligneTensorProduct
open Disk.Slots Boundary Representation
open scoped CategoryTheory.Prod TensorProduct Classical
attribute [local instance] productBraiding Abelian.hasFiniteBiproducts fusionProductCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1100000

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [BraidedFusionCategory ℂ C] [BraidedFusionCategory ℂ D]
    (X A : C) (Y B : D) (n : ℕ)

local notation "L" => LinearTensorProduct ℂ C D
local notation "P" => FusionProduct ℂ C D
local notation "J" => Mat_.embedding (LinearTensorProduct ℂ C D)
local notation "T" => LinearTensorProduct.exterior ℂ C D ⋙ Mat_.embedding (LinearTensorProduct ℂ C D)

def onPairs : (A ⟶ word X n) ⊗[ℂ] (B ⟶ word Y n) ≃ₗ[ℂ]
    ((T).obj (A,B) ⟶ word ((T).obj (X,Y)) n) :=
  let U : L := ⟨A,B⟩
  let V : L := ⟨word X n,word Y n⟩
  let e := LinearEquiv.ofBijective ((J).mapLinearMap ℂ (X := U) (Y := V))
    ⟨(J).map_injective,(J).map_surjective⟩
  e ≪≫ₗ Linear.homCongr ℂ (Iso.refl _) (powerIso (T) X Y n).symm

theorem onPairs_apply (x : A ⟶ word X n) (y : B ⟶ word Y n) :
    onPairs X A Y B n (x ⊗ₜ[ℂ] y) = (T).map (x ×ₘ y) ≫ (powerIso (T) X Y n).inv := by
  change (𝟙 _ ≫ (T).map (x ×ₘ y)) ≫ _ = _
  rw [Category.id_comp,Iso.symm_hom]

theorem onPairs_action (b : GroupOn n) (z : (A ⟶ word X n) ⊗[ℂ] (B ⟶ word Y n)) :
    onPairs X A Y B n ((multiplicities X A n).tprod (multiplicities Y B n) b z) =
      multiplicities ((T).obj (X,Y)) ((T).obj (A,B)) n b (onPairs X A Y B n z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul x y =>
    have h := power_square (T) X Y b
    unfold Square at h
    rw [tprod_apply,TensorProduct.map_tmul,onPairs_apply,onPairs_apply]
    apply (cancel_mono (powerIso (T) X Y n).hom).mp
    change ((T).map ((x ×ₘ y) ≫ (move X b ×ₘ move Y b)) ≫ _) ≫ _ =
      ((_ ≫ _) ≫ move ((T).obj (X,Y)) b) ≫ _
    rw [Functor.map_comp,Category.assoc,Iso.inv_hom_id,Category.comp_id,
      Category.assoc,Category.assoc,← h,Iso.inv_hom_id_assoc]

theorem pair_splitting_at (c : (multiplicities X A n).IsSemisimpleRepresentation)
    (d : (multiplicities Y B n).IsSemisimpleRepresentation) :
    (multiplicities ((T).obj (X,Y)) ((T).obj (A,B)) n).IsSemisimpleRepresentation := by
  let e := onPairs X A Y B n
  refine by_embedding _ _ e.symm.toLinearMap e.symm.injective ?_
    (tensor_semisimple c d)
  intro b z
  apply e.injective
  change e (e.symm _) = e _
  rw [LinearEquiv.apply_symm_apply]
  exact ((onPairs_action X A Y B n b (e.symm z)).trans
    (congrArg (multiplicities _ _ n b) (e.apply_symm_apply z))).symm

theorem pair_splitting (c : BraidSplitting C) (d : BraidSplitting D) :
    (multiplicities ((T).obj (X,Y)) ((T).obj (A,B)) n).IsSemisimpleRepresentation :=
  pair_splitting_at X A Y B n (all_braids X A c n) (all_braids Y B d n)

theorem pair_retract (Z : P) : ∃ (X : C) (Y : D), Nonempty (Retract Z ((T).obj (X,Y))) := by
  obtain ⟨⟨X,Y⟩,f,hf⟩ := (ofFusion ℂ C D).exists_epi_from_exterior
    (LocallyFinite.finite_length (k := ℂ) Z)
  let : Projective Z := projective_of_semisimple (IsMultifusionCategory.semisimple ℂ) Z
  let e := (ofFusionExteriorIso ℂ C D).app (X,Y)
  refine ⟨X,Y,⟨⟨Projective.factorThru (𝟙 Z) f ≫ e.hom,e.inv ≫ f,?_⟩⟩⟩
  rw [Category.assoc,Iso.hom_inv_id_assoc,Projective.factorThru_comp]

theorem product_splitting_at
    (c : ∀ X A : C, (multiplicities X A n).IsSemisimpleRepresentation)
    (d : ∀ Y B : D, (multiplicities Y B n).IsSemisimpleRepresentation) (U S : P) :
    (multiplicities U S n).IsSemisimpleRepresentation := by
  obtain ⟨X,Y,⟨e⟩⟩ := pair_retract U
  obtain ⟨A,B,⟨f⟩⟩ := pair_retract S
  exact by_retract U S e f (pair_splitting_at X A Y B n (c X A) (d Y B))

theorem product_splitting (c : BraidSplitting C) (d : BraidSplitting D) : BraidSplitting P :=
  fun U S _ n => product_splitting_at n (fun X A => all_braids X A c n)
    (fun Y B => all_braids Y B d n) U S

end CatLib.Frobenius.DiskMap
