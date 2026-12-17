/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:33:49 +08:00
-/
module

public import CatLib.Models.WZW.A2LevelOne
public import CatLib.Models.WZW.Fusion
public import CatLib.Models.WZW.FibonacciMatrix

/-! # Labelled modular categories in WZW conventions

Each entry supplies a modular category with an equivalence between
integrable weights and simple classes, representatives of those classes
and the prescribed conformal twists.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

/-- A concrete modular category together with its Dynkin-labelled
simple objects and their conformal twists. -/
structure Model (t : DynkinType) (k : ℕ) where
  C : Type 1
  [category : Category.{0} C]
  [modular : ModularTensorCategory ℂ C]
  labels : Weight t k ≃ SimpleClass C
  line : Weight t k → C
  repIso : ∀ a, (labels a).rep ≅ line a
  twist : ∀ a, (RibbonCategory.ribbon (C := C)).θ.hom.app (line a) = a.twist • 𝟙 (line a)

attribute [instance] Model.category Model.modular

namespace Model

theorem rank {t : DynkinType} {k : ℕ} (m : Model t k) :
    Nat.card (SimpleClass m.C) = Fintype.card (Weight t k) :=
  (Nat.card_congr m.labels.symm).trans Nat.card_eq_fintype_card

/-- The A1 model with its Dynkin labelling. -/
def rankOne (k : ℕ) : Model (.A 1) k where
  C := A1.Category k
  modular := A1.modular k
  labels := A1.labels k
  line := A1.line k
  repIso a := SimpleClass.repOfIso (A1.line k a)
  twist := A1.twist_casimir k

/-- The ALevelOne model with its Dynkin labelling. -/
def typeA (n : ℕ) [NeZero n] : Model (.A n (NeZero.pos n)) 1 where
  C := ALevelOne.Category n
  modular := ALevelOne.modular n
  labels := ALevelOne.labels n
  line := ALevelOne.line n
  repIso a := SimpleClass.repOfIso (ALevelOne.line n a)
  twist := ALevelOne.twist_eq_weight n

/-- The LevelZero model with its Dynkin labelling. -/
def trivial (t : DynkinType) : Model t 0 where
  C := LevelZero.Category t
  modular := LevelZero.modular t
  labels := LevelZero.labels t
  line := LevelZero.line t
  repIso a := SimpleClass.repOfIso (LevelZero.line t a)
  twist := LevelZero.twist_casimir t

/-- The E8LevelOne model with its Dynkin labelling. -/
def e8 : Model .E₈ 1 where
  C := E8LevelOne.Category
  modular := E8LevelOne.modular
  labels := E8LevelOne.labels
  line := E8LevelOne.line
  repIso a := SimpleClass.repOfIso (E8LevelOne.line a)
  twist := E8LevelOne.twist_casimir

/-- The G2LevelOne model with its Dynkin labelling. -/
def g2 : Model .G₂ 1 where
  C := G2LevelOne.Category
  modular := G2LevelOne.modular
  labels := G2LevelOne.labels
  line := G2LevelOne.line
  repIso a := SimpleClass.repOfIso (GradedVec.line ℂ (G2LevelOne.weight a))
  twist := G2LevelOne.twist_casimir

/-- The F4LevelOne model with its Dynkin labelling. -/
def f4 : Model .F₄ 1 where
  C := F4LevelOne.Category
  modular := F4LevelOne.modular
  labels := F4LevelOne.labels
  line := F4LevelOne.line
  repIso a := SimpleClass.repOfIso (GradedVec.line ℂ (F4LevelOne.weight a))
  twist := F4LevelOne.twist_casimir

end Model

end CatLib.WZW
