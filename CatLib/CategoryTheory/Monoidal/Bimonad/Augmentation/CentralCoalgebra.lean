/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 18:04:11 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.CentralMonoid
public import Mathlib.CategoryTheory.Monoidal.Comon_
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The coalgebra of the regular augmentation in the lax center -/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category Functor.OplaxMonoidal MonadAlgebras
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] {T : Monad C} [IsBimonad T]
set_option maxHeartbeats 650000
namespace Regular
variable (a : Regular T)
local notation "A" => T.free.obj (𝟙_ C)
local notation "H" => T.obj (𝟙_ C)
local notation "ι" => T.η.app (𝟙_ C)
local notation "F" => a.toAugmentation.trivial

def diag (T : Monad C) [IsBimonad T] : T.free.obj (𝟙_ C) ⟶
    T.free.obj (𝟙_ C) ⊗ T.free.obj (𝟙_ C) :=
  T.free.map (λ_ (𝟙_ C)).inv ≫ δ T.free (𝟙_ C) (𝟙_ C)

def diagonal (T : Monad C) [IsBimonad T] : T.obj (𝟙_ C) ⟶ T.obj (𝟙_ C) ⊗ T.obj (𝟙_ C) :=
  (diag T).f

local notation "d" => diagonal T
local notation "p" => η T.toFunctor

variable (T) in
@[instance_reducible] def comon : ComonObj H := by
  let := ComonObj.instTensorUnit C
  let q : ComonObj H := Functor.obj.instComonObj (𝟙_ C) T.toFunctor
  have ep : q.counit = p := by
    change T.map (𝟙 (𝟙_ C)) ≫ p = p
    rw [T.map_id,id_comp]
  exact {
    counit := p
    comul := d
    counit_comul := by rw [← ep]; exact q.counit_comul
    comul_counit := by rw [← ep]; exact q.comul_counit
    comul_assoc := q.comul_assoc }

@[reassoc] theorem one_diagonal : ι ≫ d = (λ_ (𝟙_ C)).inv ≫ (ι ⊗ₘ ι) := by
  change ι ≫ T.map (λ_ (𝟙_ C)).inv ≫ δ T.toFunctor _ _ = _
  rw [← assoc,← T.unit_naturality C,assoc,IsBimonad.unit_tensor]

theorem s_counit (X : C) : a.s X ≫ X ◁ p = p ▷ X ≫ (λ_ X).hom ≫ (ρ_ X).inv := by
  suffices h : a.σ X ≫ F X ◁ η T.free =
      η T.free ▷ F X ≫ (λ_ (F X)).hom ≫ (ρ_ (F X)).inv from congrArg Monad.Algebra.Hom.f h
  apply a.ext
  change ι ▷ X ≫ a.s X ≫ X ◁ p = ι ▷ X ≫ p ▷ X ≫ (λ_ X).hom ≫ (ρ_ X).inv
  erw [a.s_one_assoc,← whiskerLeft_comp,← comp_whiskerRight_assoc,
    IsBimonad.unit_one,whiskerLeft_id,comp_id,id_whiskerRight,id_comp]

theorem s_diagonal (X : C) :
    a.s X ≫ X ◁ d = d ▷ X ≫ (α_ H H X).hom ≫ H ◁ a.s X ≫ (α_ H X H).inv ≫
      a.s X ▷ H ≫ (α_ X H H).hom := by
  suffices h : a.σ X ≫ F X ◁ diag T = diag T ▷ F X ≫ (α_ A A (F X)).hom ≫
      A ◁ a.σ X ≫ (α_ A (F X) A).inv ≫ a.σ X ▷ A ≫ (α_ (F X) A A).hom from
    congrArg Monad.Algebra.Hom.f h
  apply a.ext
  change ι ▷ X ≫ a.s X ≫ X ◁ d = ι ▷ X ≫ d ▷ X ≫ (α_ H H X).hom ≫ H ◁ a.s X ≫
    (α_ H X H).inv ≫ a.s X ▷ H ≫ (α_ X H H).hom
  erw [a.s_one_assoc,← whiskerLeft_comp,← comp_whiskerRight_assoc,one_diagonal,
    comp_whiskerRight,assoc,tensorHom_def' ι ι,comp_whiskerRight,assoc,
    associator_naturality_left_assoc,← whisker_exchange_assoc,
    associator_naturality_middle_assoc,← whiskerLeft_comp_assoc,a.s_one,
    associator_inv_naturality_left_assoc,← comp_whiskerRight_assoc,a.s_one]
  simp only [whiskerLeft_comp,comp_whiskerRight,assoc]
  monoidal

end Regular
end CatLib.Bimonad
