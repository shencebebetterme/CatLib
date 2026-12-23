/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 17:08:17 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.CentralizerTensor
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.OplaxCenter
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Interchange

/-! # Compatibility of stacking with the tensor and unit identities -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
namespace Centralizer
variable {T : Monad C}
local notation "F" => T.toFunctor
local notation "μ₀" => T.μ.app
local notation "η₀" => T.η.app
variable [IsBimonad T]
open Functor.OplaxMonoidal IsBimonad
variable {X Y Z U V W : C}

def Binary (p : Pass T X U) (p' : Pass T U U) : Prop :=
  ∀ A B, p.app (A ⊗ B) ≫ δ (F) A B ▷ U = vertical (p.app A) (p'.app B)

omit [IsBimonad T] in
theorem stack_horizontal (p : Pass T X U) (q : Pass T Y V) (A : C) :
    (stack p q).app A = horizontal (p.app (T.obj A) ≫ (μ₀) A ▷ U) (q.app A) := by
  rw [← horizontal_close]
  simp only [stack,horizontal,assoc]

def liftPass (p : Pass T X U) (A : C) : X ⊗ T.obj A ⟶ T.obj A ⊗ U :=
  p.app (T.obj A) ≫ (μ₀) A ▷ U

theorem lift_binary {p : Pass T X U} {p' : Pass T U U} (h : Binary p p') (A B : C) :
    liftPass p (A ⊗ B) ≫ δ (F) A B ▷ U =
      X ◁ δ (F) A B ≫ vertical (liftPass p A) (liftPass p' B) := by
  have n : X ◁ δ (F) A B ≫ p.app (T.obj A ⊗ T.obj B) =
      p.app (T.obj (A ⊗ B)) ≫ T.map (δ (F) A B) ▷ U := p.naturality _
  unfold liftPass
  rw [assoc,← comp_whiskerRight,mul_tensor,comp_whiskerRight,comp_whiskerRight,← assoc,n.symm,
    assoc,← assoc (p.app _),h,vertical_close]

theorem stack_binary {p : Pass T X U} {p' : Pass T U U} {q : Pass T Y V} {q' : Pass T V V}
    (h : Binary p p') (k : Binary q q') :
    Binary (stack p q) (stack p' q') := by
  intro A B
  simp only [stack_horizontal]
  erw [horizontal_slide _ _ _ _ _ (lift_binary h A B),k,interchange]
  rfl

theorem binary_iff (p : Pass T X X) : Binary p p ↔ TensorLaw X p := by
  unfold Binary TensorLaw
  apply forall_congr'
  intro A
  apply forall_congr'
  intro B
  unfold vertical split
  rw [← cancel_epi (α_ X A B).hom,← cancel_mono (α_ (T.obj A) (T.obj B) X).hom]
  simp [assoc]

def close (p : Pass T X U) : X ⟶ U :=
  (ρ_ X).inv ≫ p.app (𝟙_ C) ≫ η (F) ▷ U ≫ (λ_ U).hom

theorem close_stack (p : Pass T X U) (q : Pass T Y V) :
    close (stack p q) = close p ⊗ₘ close q := by
  have n : X ◁ η (F) ≫ p.app (𝟙_ C) =
      p.app (T.obj (𝟙_ C)) ≫ T.map (η (F)) ▷ U := p.naturality _
  have e : liftPass p (𝟙_ C) ≫ η (F) ▷ U = X ◁ η (F) ≫ p.app (𝟙_ C) ≫ η (F) ▷ U := by
    rw [liftPass,assoc,← comp_whiskerRight,mul_one,comp_whiskerRight,← assoc,n.symm,assoc]
  unfold close
  rw [stack_horizontal,← assoc (horizontal _ _)]
  erw [horizontal_slide _ _ _ _ _ e,tensorHom_def']
  unfold horizontal
  monoidal

theorem empty_binary : Binary (emptyPass T) (emptyPass T) := by
  intro A B
  dsimp only [emptyPass,vertical]
  erw [assoc,assoc,← rightUnitor_inv_naturality,← assoc ((η₀) _),unit_tensor,tensorHom_def]
  monoidal

theorem close_empty : close (emptyPass T) = 𝟙 _ := by
  dsimp only [close,emptyPass]
  erw [assoc,assoc,← rightUnitor_inv_naturality_assoc,← assoc ((η₀) _),unit_one]
  monoidal

end Centralizer
end CatLib.HopfDouble
