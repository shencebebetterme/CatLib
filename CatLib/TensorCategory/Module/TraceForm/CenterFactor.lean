/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 13:54:36 +08:00
-/
module

public import CatLib.TensorCategory.Module.TraceForm.Factor
public import CatLib.TensorCategory.Module.FullCenterAlgebra

/-! # The full center takes direct factors to direct factors -/

@[expose] public section
noncomputable section
namespace CatLib.AlgebraFactor
open CategoryTheory MonoidalCategory MonObj Limits FullCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [MonoidalCategory C] {A B : C} [MonObj A] [MonObj B]
  (e : AlgebraFactor A B) (P : FullCenter A) (Q : FullCenter B)

theorem central_inc {Z : Center C} {z : Z.1 ⟶ B} (h : IsCentralMap B Z z) :
    IsCentralMap A Z (z ≫ e.inc) := by
  unfold IsCentralMap at *
  rw [comp_whiskerRight,whiskerLeft_comp,Category.assoc,Category.assoc (A ◁ z),e.right,e.left,
    ← whisker_exchange_assoc,whisker_exchange_assoc e.proj z,
    ← Category.assoc (z ▷ B),h,Category.assoc,HalfBraiding.naturality_assoc]
  simp only [Category.assoc]

theorem central_proj {Z : Center C} {z : Z.1 ⟶ A} (h : IsCentralMap A Z z) :
    IsCentralMap B Z (z ≫ e.proj) := by
  let := e.inc_mono
  apply (cancel_mono e.inc).mp
  unfold IsCentralMap at *
  have w := congrArg (fun f => Z.1 ◁ e.inc ≫ f) h
  rw [whisker_exchange_assoc,e.left,← comp_whiskerRight_assoc,HalfBraiding.naturality_assoc,
    ← whisker_exchange_assoc,e.right,← whiskerLeft_comp_assoc] at w
  simpa only [Category.assoc] using w

def inclusion : Q.obj ⟶ P.obj := P.lift _ (e.central_inc Q.central)
def projection : P.obj ⟶ Q.obj := Q.lift _ (e.central_proj P.central)

@[reassoc] theorem inclusion_map :
    (e.inclusion P Q).f ≫ P.map = Q.map ≫ e.inc := P.fac _ _
@[reassoc] theorem projection_map :
    (e.projection P Q).f ≫ Q.map = P.map ≫ e.proj := Q.fac _ _

@[reassoc] private theorem mul_map :
    (μ[P.obj]).f ≫ P.map = (P.map ⊗ₘ P.map) ≫ μ[A] := P.fac _ _

def center : AlgebraFactor P.obj Q.obj where
  inc := e.inclusion P Q
  proj := e.projection P Q
  split := by
    apply Q.hom_ext
    change ((e.inclusion P Q).f ≫ (e.projection P Q).f) ≫ Q.map = 𝟙 _ ≫ Q.map
    rw [Category.assoc,projection_map,inclusion_map_assoc,split,Category.comp_id,Category.id_comp]
  left := by
    apply P.hom_ext
    change (P.obj.1 ◁ (e.inclusion P Q).f ≫ (μ[P.obj]).f) ≫ P.map =
      ((e.projection P Q).f ▷ Q.obj.1 ≫ (μ[Q.obj]).f ≫ (e.inclusion P Q).f) ≫ P.map
    simp only [Category.assoc,inclusion_map,mul_map,mul_map_assoc]
    rw [tensorHom_def'_assoc,← whiskerLeft_comp_assoc,inclusion_map,
      MonoidalCategory.tensorHom_def_assoc Q.map Q.map,← comp_whiskerRight_assoc,projection_map,
      whiskerLeft_comp,Category.assoc,whisker_exchange_assoc P.map e.inc,e.left,
      comp_whiskerRight,Category.assoc,← whisker_exchange_assoc e.proj Q.map,
      whisker_exchange_assoc P.map Q.map]
  right := by
    apply P.hom_ext
    change ((e.inclusion P Q).f ▷ P.obj.1 ≫ (μ[P.obj]).f) ≫ P.map =
      (Q.obj.1 ◁ (e.projection P Q).f ≫ (μ[Q.obj]).f ≫ (e.inclusion P Q).f) ≫ P.map
    simp only [Category.assoc,inclusion_map,mul_map,mul_map_assoc]
    rw [MonoidalCategory.tensorHom_def_assoc,← comp_whiskerRight_assoc,inclusion_map,
      tensorHom_def'_assoc Q.map Q.map,← whiskerLeft_comp_assoc,projection_map,
      comp_whiskerRight,Category.assoc,← whisker_exchange_assoc e.inc P.map,e.right,
      whiskerLeft_comp,Category.assoc,whisker_exchange_assoc Q.map e.proj,
      ← whisker_exchange_assoc Q.map P.map]

end CatLib.AlgebraFactor
