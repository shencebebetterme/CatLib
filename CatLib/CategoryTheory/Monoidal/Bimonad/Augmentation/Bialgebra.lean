/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 18:05:36 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.CentralCoalgebra
public import CatLib.CategoryTheory.Monoidal.CentralInterchange
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The induced lax central bialgebra and the comonoidal comparison -/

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
local notation "d" => diagonal T
local notation "p" => η T.toFunctor
open CentralHopf

private theorem s_insert (X : C) : ι ▷ X ≫ a.s X =
    ((λ_ X).hom ≫ (ρ_ X).inv) ≫ X ◁ ι := by rw [assoc,a.s_one]

theorem m_counit : a.m ≫ p = (p ⊗ₘ p) ≫ (λ_ (𝟙_ C)).hom := by
  suffices h : a.product ≫ η T.free =
      (η T.free ⊗ₘ (a.map p ≫ a.unitIso.hom)) ≫ (λ_ _).hom by
    have t := congrArg Monad.Algebra.Hom.f h
    change a.m ≫ p = (p ⊗ₘ (p ≫ 𝟙 _)) ≫ (λ_ _).hom at t
    simpa only [comp_id] using t
  apply a.ext
  change ι ▷ H ≫ a.m ≫ p = ι ▷ H ≫ (p ⊗ₘ (p ≫ 𝟙 _)) ≫ (λ_ _).hom
  erw [comp_id,a.one_m_assoc,MonoidalCategory.tensorHom_def,assoc,
    ← comp_whiskerRight_assoc,IsBimonad.unit_one,id_whiskerRight,id_comp,leftUnitor_naturality]

theorem m_diagonal : a.m ≫ d = (d ⊗ₘ d) ≫ cross H (a.s H) H ≫ (a.m ⊗ₘ a.m) := by
  suffices h : a.product ≫ diag T = (diag T ⊗ₘ (a.map d ≫ (a.pair H H).hom)) ≫
      cross A (a.σ H) (F H) ≫ (a.product ⊗ₘ a.product) by
    have t := congrArg Monad.Algebra.Hom.f h
    change a.m ≫ d = (d ⊗ₘ (d ≫ 𝟙 _)) ≫ cross H (a.s H) H ≫ (a.m ⊗ₘ a.m) at t
    simpa only [comp_id] using t
  apply a.ext
  change ι ▷ H ≫ a.m ≫ d =
    ι ▷ H ≫ (d ⊗ₘ (d ≫ 𝟙 _)) ≫ cross H (a.s H) H ≫ (a.m ⊗ₘ a.m)
  erw [comp_id,a.one_m_assoc,MonoidalCategory.tensorHom_def' d,assoc,← whisker_exchange_assoc,
    ← comp_whiskerRight_assoc,one_diagonal,comp_whiskerRight,assoc,
    cross_left_assoc H ι ι (s_insert a H),tensorHom_comp_tensorHom,a.one_m]
  unfold cross
  monoidal

@[reassoc] theorem u_tensor (X Y : C) :
    δ T.toFunctor X Y ≫ ((a.u X).f ⊗ₘ (a.u Y).f) =
      (a.u (X ⊗ Y)).f ≫ d ▷ (X ⊗ Y) ≫ cross H (a.s X) Y := by
  suffices h : δ T.free X Y ≫ (a.u X ⊗ₘ a.u Y) =
      a.u (X ⊗ Y) ≫ A ◁ (a.pair X Y).hom ≫ diag T ▷ (F X ⊗ F Y) ≫ cross A (a.σ X) (F Y) by
    have t := congrArg Monad.Algebra.Hom.f h
    change δ T.toFunctor X Y ≫ ((a.u X).f ⊗ₘ (a.u Y).f) =
      (a.u (X ⊗ Y)).f ≫ H ◁ 𝟙 (X ⊗ Y) ≫ d ▷ (X ⊗ Y) ≫ cross H (a.s X) Y at t
    erw [whiskerLeft_id,id_comp] at t
    exact t
  apply free_ext
  change T.η.app (X ⊗ Y) ≫ δ T.toFunctor X Y ≫ ((a.u X).f ⊗ₘ (a.u Y).f) =
    T.η.app (X ⊗ Y) ≫ (a.u (X ⊗ Y)).f ≫ H ◁ 𝟙 (X ⊗ Y) ≫ d ▷ (X ⊗ Y) ≫ cross H (a.s X) Y
  erw [IsBimonad.unit_tensor_assoc,tensorHom_comp_tensorHom,a.u_unit,a.u_unit,
    a.u_unit_assoc,whiskerLeft_id,id_comp,← comp_whiskerRight_assoc,one_diagonal,
    comp_whiskerRight,assoc,cross_left Y ι ι (s_insert a X),← tensorHom_comp_tensorHom]
  unfold cross
  monoidal

end Regular
end CatLib.Bimonad
