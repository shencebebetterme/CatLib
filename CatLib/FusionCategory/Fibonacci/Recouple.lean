/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 14:49:39 +08:00
-/
module

public import CatLib.FusionCategory.Fibonacci.Square

/-! # Recoupling a Fibonacci string over any object

The change of basis on `X ⊗ X ⊗ X` acts by the same matrix after tensoring
with an arbitrary fourth object, on either side. Here the basis vectors
are written with right-associated left translates and left-associated
right translates.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci
open CategoryTheory MonoidalCategory MonoidalPreadditive
open scoped goldenRatio Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

variable {X Y m n p q : C}

theorem alpha_id : alpha + alpha * alpha = 1 := by
  have hp : (φ : ℂ)^2 = φ + 1 := by exact_mod_cast Real.goldenRatio_sq
  unfold alpha
  linear_combination hp

namespace Local

variable (a : Local X)

def cupL (m : C) : m ⟶ X ⊗ (X ⊗ m) :=
  (λ_ m).inv ≫ a.cup ▷ m ≫ (α_ X X m).hom

def trL (m : C) : X ⊗ m ⟶ X ⊗ (X ⊗ m) := a.tr ▷ m ≫ (α_ X X m).hom

def cupR (m : C) : m ⟶ (m ⊗ X) ⊗ X :=
  (ρ_ m).inv ≫ m ◁ a.cup ≫ (α_ m X X).inv

def trR (m : C) : m ⊗ X ⟶ (m ⊗ X) ⊗ X := m ◁ a.tr ≫ (α_ m X X).inv

theorem unitL (m : C) : a.cupL m ≫ X ◁ a.trL m = a.cupL m ≫ a.trL (X ⊗ m) := by
  have eq := (λ_ m).inv ≫=
    (congrArg (· ▷ m) a.unit) =≫ (α_ (X ⊗ X) X m).hom ≫ (α_ X X (X ⊗ m)).hom
  unfold cupL trL
  refine Eq.trans ?_ (eq.trans ?_) <;> monoidal

theorem moveL (m : C) : X ◁ a.cupL m =
    alpha • a.cupL (X ⊗ m) + alpha • (a.trL m ≫ a.trL (X ⊗ m)) := by
  have eq := (congrArg (· ▷ m) a.move) =≫
    (α_ (X ⊗ X) X m).hom ≫ (α_ X X (X ⊗ m)).hom
  rw [MonoidalPreadditive.add_whiskerRight,MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.smul_whiskerRight,Preadditive.add_comp,Linear.smul_comp,Linear.smul_comp] at eq
  unfold cupL trL
  refine Eq.trans ?_ (eq.trans ?_)
  · monoidal
  · congr 1 <;> apply congrArg (alpha • ·) <;> monoidal

theorem stayL (m : C) : a.trL m ≫ X ◁ a.trL m =
    a.cupL (X ⊗ m) + (-alpha) • (a.trL m ≫ a.trL (X ⊗ m)) := by
  have eq := (congrArg (· ▷ m) a.stay) =≫
    (α_ (X ⊗ X) X m).hom ≫ (α_ X X (X ⊗ m)).hom
  rw [MonoidalPreadditive.add_whiskerRight,MonoidalLinear.smul_whiskerRight,
    Preadditive.add_comp,Linear.smul_comp] at eq
  unfold cupL trL
  refine Eq.trans ?_ (eq.trans ?_)
  · monoidal
  · congr 1
    · monoidal
    · apply congrArg ((-alpha) • ·)
      monoidal

theorem stay_inv : a.tr ≫ a.tr ▷ X ≫ (α_ X X X).hom =
    ((ρ_ X).inv ≫ X ◁ a.cup) + (-alpha) • (a.tr ≫ X ◁ a.tr) := by
  apply (cancel_mono (α_ X X X).inv).mp
  simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id,Preadditive.add_comp,
    Linear.smul_comp,a.move,a.stay]
  rw [smul_add,smul_smul,← add_assoc,add_assoc _ (alpha • _) ((-alpha) • _),
    add_comm (alpha • (a.tr ≫ _)) ((-alpha) • _),← add_assoc,← add_smul,add_neg_cancel,
    zero_smul,zero_add,← add_smul,neg_mul_neg,alpha_id,one_smul]

theorem stayR (m : C) : a.trR m ≫ a.trR m ▷ X =
    a.cupR (m ⊗ X) + (-alpha) • (a.trR m ≫ a.trR (m ⊗ X)) := by
  have eq := (congrArg (m ◁ ·) a.stay_inv) =≫
    (α_ m X (X ⊗ X)).inv ≫ (α_ (m ⊗ X) X X).inv
  rw [MonoidalPreadditive.whiskerLeft_add,MonoidalLinear.whiskerLeft_smul,
    Preadditive.add_comp,Linear.smul_comp] at eq
  unfold cupR trR
  refine Eq.trans ?_ (eq.trans ?_)
  · monoidal
  · congr 1
    · monoidal
    · apply congrArg ((-alpha) • ·)
      monoidal

end Local
end CatLib.Fibonacci
