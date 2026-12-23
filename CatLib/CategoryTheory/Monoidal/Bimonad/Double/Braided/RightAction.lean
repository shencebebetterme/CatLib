/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 18:06:08 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.Mirror

/-! # Right multiplication by a braided Hopf algebra as a Hopf monad -/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open BraidedCategory
set_option maxHeartbeats 550000
namespace RightAlgebra
open scoped MonObj ComonObj HopfObj
variable [BraidedCategory C] (A : C)

@[instance_reducible]
def braiding (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C] :
    @BraidedCategory C _ (tensorReversal C) :=
  @BraidedCategory.mk C _ (tensorReversal C) (fun X Y => β_ Y X)
    (fun X {_ _} f => braiding_naturality_left f X)
    (fun {_ _} f Z => braiding_naturality_right Z f)
    (fun X Y Z => hexagon_reverse Z Y X)
    (fun X Y Z => hexagon_forward Z Y X)

section
variable [BimonObj A]

@[instance_reducible]
def flipMon : @MonObj C _ (tensorReversal C) A := by
  refine @MonObj.mk C _ (tensorReversal C) A η[A] μ[A] (MonObj.mul_one A)
    (MonObj.one_mul A) ?_
  change A ◁ μ[A] ≫ μ[A] = (α_ A A A).inv ≫ μ[A] ▷ A ≫ μ[A]
  rw [MonObj.mul_assoc,Iso.inv_hom_id_assoc]

@[instance_reducible]
def flipComon : @ComonObj C _ (tensorReversal C) A := by
  refine @ComonObj.mk C _ (tensorReversal C) A ε[A] Δ[A] (ComonObj.comul_counit A)
    (ComonObj.counit_comul A) ?_
  change Δ[A] ≫ Δ[A] ▷ A = Δ[A] ≫ A ◁ Δ[A] ≫ (α_ A A A).inv
  rw [← assoc Δ[A],ComonObj.comul_assoc,assoc,assoc,Iso.hom_inv_id,comp_id]

@[instance_reducible]
def flipBimon : @BimonObj C _ (tensorReversal C) (braiding C) A := by
  refine @BimonObj.mk C _ (tensorReversal C) (braiding C) A (flipMon A) (flipComon A)
    ?_ ?_ ?_ (BimonObj.one_counit A)
  · exact (BimonObj.mul_comul A).trans
      (congrArg (fun f : (A ⊗ A) ⊗ A ⊗ A ⟶ (A ⊗ A) ⊗ A ⊗ A =>
        (Δ[A] ⊗ₘ Δ[A]) ≫ f ≫ (μ[A] ⊗ₘ μ[A])) (swapped A).symm)
  · change η[A] ≫ Δ[A] = (ρ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[A])
    rw [← unitors_inv_equal]
    exact BimonObj.one_comul A
  · change μ[A] ≫ ε[A] = (ε[A] ⊗ₘ ε[A]) ≫ (ρ_ (𝟙_ C)).hom
    rw [← unitors_equal]
    exact BimonObj.mul_counit A

def central : @CentralBialg C _ (tensorReversal C) :=
  @CentralBialg.ofBraided C _ (tensorReversal C) (braiding C) A (flipBimon A)

def action : Augmented C := by
  let B := central A
  let := tensorReversal C
  exact B.realize.flip

theorem action_mirror : (action A).Mirror := by
  have b : @CentralBialg.Standard C _ (tensorReversal C) (braiding C) (central A) :=
    fun _ => rfl
  have c := @CentralBialg.compatible C _ (tensorReversal C) (braiding C) (central A) b
  intro X
  apply (Iso.eq_comp_inv _).mpr
  exact ((@Augmentation.compatible_iff C _ (tensorReversal C) (braiding C) _ _ _).mp c X).symm

theorem action_functor : (action A).T.toFunctor = tensorRight A := rfl

theorem action_unit (X : C) : (action A).T.η.app X = (ρ_ X).inv ≫ X ◁ η[A] := rfl

theorem action_mul (X : C) : (action A).T.μ.app X = (α_ X A A).hom ≫ X ◁ μ[A] := rfl

theorem action_tensor (X Y : C) :
    Functor.OplaxMonoidal.δ (action A).T.toFunctor X Y =
      (X ⊗ Y) ◁ Δ[A] ≫ tensorμ X Y A A := by
  apply congrArg ((X ⊗ Y) ◁ Δ[A] ≫ ·)
  change (α_ _ _ _).inv ≫ (α_ _ _ _).hom ▷ A ≫
    (X ◁ (β_ Y A).hom) ▷ A ≫ (α_ _ _ _).inv ▷ A ≫ (α_ _ _ _).hom = _
  unfold tensorμ
  monoidal

end

variable [HopfObj A] [IsIso 𝒮[A]]

@[instance_reducible]
def flipHopf : @HopfObj C _ (tensorReversal C) (braiding C) A :=
  @HopfObj.mk C _ (tensorReversal C) (braiding C) A (flipBimon A) 𝒮[A]
    (HopfObj.antipode_right A) (HopfObj.antipode_left A)

theorem fusion : LeftFusionInvertible (action A).T ∧ RightFusionInvertible (action A).T := by
  have h := @CentralBialg.ofBraided_hopf C _ (tensorReversal C) (braiding C) A
    (flipHopf A) (inferInstanceAs (IsIso 𝒮[A]))
  have d := @CentralBialg.criterion C _ (tensorReversal C) (central A)
  have w := (d.1.trans d.2).mpr h
  exact ⟨fun X Y => w.2 Y X,fun X Y => w.1 Y X⟩

end RightAlgebra
end CatLib.Bimonad
