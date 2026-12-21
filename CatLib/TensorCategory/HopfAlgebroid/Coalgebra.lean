/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:57:14 +08:00
-/
module

public import CatLib.TensorCategory.HopfAlgebroid.Pure
public import Mathlib.CategoryTheory.Monoidal.Comon_

/-! # The regular module as a coalgebra over the base -/
@[expose] public section
noncomputable section
namespace CatLib.HopfAlgebroid
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
open MonoidalCategory Bimonad
universe u v
open scoped ModuleCat
variable (k R A : Type u) [Field k] [Ring R] [Algebra k R] [Ring A] [Algebra k A]
namespace Presentation
open FiniteEilenbergWatts Functor.LaxMonoidal
variable {k R A} [FiniteDimensional k R] [IsNoetherianRing R]
    [MonoidalCategory (FGModuleCat.{u} A)] (p : Presentation k R A) [p.U.Monoidal]
local notation "J" => 𝟙_ (FGModuleCat A)
local notation "G" => regular A

variable {X Y : FGModuleCat.{u} A}

theorem tensor_element (x : X) (y : Y) :
    element _ (p.pure (G) (G) (1 : A) (1 : A)) ≫ (element _ x ⊗ₘ element _ y) =
      element _ (p.pure X Y x y) := by
  rw [element_comp,pure_map,element_apply,element_apply,one_smul,one_smul]

def comult : (G) ⟶ (G) ⊗ (G) := element _ (p.pure (G) (G) (1 : A) (1 : A))

def counit : (G) ⟶ (J) := element _ p.one

theorem comult_left (x : X) :
    p.comult ≫ element X x ▷ (G) = element _ (p.pure X (G) x (1 : A)) := by
  have h := p.tensor_element (X := X) (Y := G) x (1 : A)
  rw [element_one,tensorHom_id] at h
  exact h

theorem comult_right (y : Y) :
    p.comult ≫ (G) ◁ element Y y = element _ (p.pure (G) Y (1 : A) y) := by
  have h := p.tensor_element (X := G) (Y := Y) (1 : A) y
  rw [element_one,id_tensorHom] at h
  exact h

@[instance_reducible] def regularCoalgebra : ComonObj (G) where
  comul := p.comult
  counit := p.counit
  counit_comul := by
    apply (cancel_mono (λ_ (G)).hom).mp
    rw [counit,comult_left,element_comp,pure_left,element_one,Iso.inv_hom_id]
  comul_counit := by
    apply (cancel_mono (ρ_ (G)).hom).mp
    rw [counit,comult_right,element_comp,pure_right,element_one,Iso.inv_hom_id]
  comul_assoc := by
    have h : p.comult = element _ (p.pure (G) (G) (1 : A) (1 : A)) := rfl
    rw [← assoc]
    conv_lhs => arg 2; rw [h]
    conv_rhs => arg 1; arg 2; rw [h]
    rw [comult_left,comult_right,element_comp,pure_assoc]

/-- The base coalgebra on A. -/
@[instance_reducible] def coalgebra : ComonObj (p.U.obj (G)) := by
  let := p.regularCoalgebra
  exact CategoryTheory.Functor.obj.instComonObj (G) p.U

end Presentation
end CatLib.HopfAlgebroid
