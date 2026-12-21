/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:58:17 +08:00
-/
module

public import CatLib.TensorCategory.HopfAlgebroid.Coalgebra

/-! # The two formulas for the action of the reconstructed algebra -/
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
open Functor.Monoidal Functor.OplaxMonoidal
local notation "H" => CategoryTheory.Functor.obj (Presentation.U p) (regular A)

def tensorCoord (X Y : FGModuleCat.{u} A) :
    (X ⊗ Y : FGModuleCat.{u} A) ≃+ (p.U.obj X ⊗ p.U.obj Y).V :=
  (p.coord _).trans
    (((FiniteBimodule.forget k R ⋙ forget₂ _ (ModuleCat R)).mapIso
      (μIso p.U X Y).symm).toLinearEquiv.toAddEquiv)

def unitCoord : (J) ≃+ R :=
  (p.coord _).trans
    (((FiniteBimodule.forget k R ⋙ forget₂ _ (ModuleCat R)).mapIso
      (εIso p.U).symm).toLinearEquiv.toAddEquiv)

variable {X Y Z W : FGModuleCat.{u} A}

theorem tensorCoord_pure (x : X) (y : Y) :
    p.tensorCoord X Y (p.pure X Y x y) = pair _ _ (p.coord X x) (p.coord Y y) := by
  change applyMap (δ p.U _ _) (p.coord _ _) = _
  rw [coord_pure,← apply_comp,μ_δ]
  rfl

theorem unitCoord_one : p.unitCoord p.one = 1 := by
  change applyMap (η p.U) (p.coord _ _) = _
  rw [coord_one,← apply_comp,ε_η]
  rfl

theorem tensorCoord_map (f : X ⟶ Z) (g : Y ⟶ W) (v : (X ⊗ Y : FGModuleCat.{u} A)) :
    p.tensorCoord Z W ((f ⊗ₘ g).hom.hom v) =
      applyMap (p.U.map f ⊗ₘ p.U.map g) (p.tensorCoord X Y v) := by
  change applyMap (δ p.U _ _) (p.coord _ _) =
    applyMap _ (applyMap (δ p.U _ _) (p.coord _ _))
  rw [coord_map,← apply_comp,← apply_comp,δ_natural]

def delta (a : A) : (H ⊗ H).V := applyMap p.coalgebra.comul (p.coord (G) a)
def eps (a : A) : R := applyMap p.coalgebra.counit (p.coord (G) a)

theorem delta_apply (a : A) :
    p.delta a = p.tensorCoord (G) (G) (a • p.pure (G) (G) (1 : A) (1 : A)) := by
  change applyMap (p.U.map p.comult ≫ δ p.U _ _) (p.coord (G) a) = _
  rw [apply_comp]
  change applyMap _ ((p.U.map p.comult).hom.hom.hom _) = _
  rw [← coord_map]
  rfl

theorem eps_apply (a : A) : p.eps a = p.unitCoord (a • p.one) := by
  change applyMap (p.U.map p.counit ≫ η p.U) (p.coord (G) a) = _
  rw [apply_comp]
  change applyMap _ ((p.U.map p.counit).hom.hom.hom _) = _
  rw [← coord_map]
  rfl

theorem delta_one : p.delta 1 = pair (H) (H) (p.coord (G) (1 : A)) (p.coord (G) (1 : A)) := by
  rw [delta_apply,one_smul,tensorCoord_pure]

theorem eps_one : p.eps 1 = 1 := by rw [eps_apply,one_smul,unitCoord_one]

/-- The action of a on x ⊗ y is Δ(a) evaluated on the two module elements. -/
theorem delta_action (a : A) (x : X) (y : Y) :
    applyMap (p.U.map (element X x) ⊗ₘ p.U.map (element Y y)) (p.delta a) =
      p.tensorCoord X Y (a • p.pure X Y x y) := by
  have h := congrArg (fun f : (G) ⟶ X ⊗ Y => f.hom.hom a) (p.tensor_element x y)
  rw [delta_apply,← tensorCoord_map]
  exact congrArg (p.tensorCoord X Y) h

end Presentation
end CatLib.HopfAlgebroid
