/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:56:16 +08:00
-/
module

public import CatLib.TensorCategory.HopfAlgebroid.Modules
public import CatLib.CategoryTheory.Abelian.FiniteWattsAssociator

/-! # Pure tensors in the module presentation -/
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

section
variable {M N P : FiniteBimodule k R}

abbrev applyMap (f : M ⟶ N) (x : M.V) : N.V := f.hom.hom.hom x

omit [FiniteDimensional k R] [IsNoetherianRing R] in
theorem apply_comp (f : M ⟶ N) (g : N ⟶ P) (x : M.V) :
    applyMap (f ≫ g) x = applyMap g (applyMap f x) := rfl

theorem pair_right (f : M ⟶ P) (x : M.V) (y : N.V) :
    applyMap (f ▷ N) (pair M N x y) = pair P N (applyMap f x) y := by
  rw [← tensorHom_id]
  exact pair_map f (𝟙 N) x y

theorem pair_left (g : N ⟶ P) (x : M.V) (y : N.V) :
    applyMap (M ◁ g) (pair M N x y) = pair M P x (applyMap g y) := by
  rw [← id_tensorHom]
  exact pair_map (𝟙 M) g x y

end

def pure (X Y : FGModuleCat.{u} A) (x : X) (y : Y) : (X ⊗ Y : FGModuleCat.{u} A) :=
  (p.coord _).symm (applyMap (μ p.U X Y) (pair _ _ (p.coord X x) (p.coord Y y)))

def one : (J) := (p.coord _).symm (applyMap (ε p.U) baseOne)

variable {X Y Z W : FGModuleCat.{u} A}

theorem coord_pure (x : X) (y : Y) :
    p.coord _ (p.pure X Y x y) = applyMap (μ p.U X Y) (pair _ _ (p.coord X x) (p.coord Y y)) :=
  AddEquiv.apply_symm_apply _ _

theorem coord_one :
    p.coord _ p.one = applyMap (ε p.U) baseOne := AddEquiv.apply_symm_apply _ _

theorem pure_map (f : X ⟶ Z) (g : Y ⟶ W) (x : X) (y : Y) :
    (f ⊗ₘ g).hom.hom (p.pure X Y x y) = p.pure Z W (f.hom.hom x) (g.hom.hom y) := by
  apply (p.coord _).injective
  rw [coord_map,coord_pure,coord_pure,coord_map,coord_map,← pair_map]
  exact congrArg (fun q => applyMap q (pair _ _ (p.coord X x) (p.coord Y y)))
    (μ_natural p.U f g).symm

theorem pure_left (x : X) :
    (λ_ X).hom.hom.hom (p.pure _ _ p.one x) = x := by
  apply (p.coord _).injective
  rw [coord_map,coord_pure,coord_one]
  have h := congrArg (fun q => applyMap q (pair _ _ baseOne (p.coord X x)))
    (left_unitality p.U X)
  rw [apply_comp,apply_comp,pair_right] at h
  exact h.symm.trans (left_pair _ _)

theorem pure_right (x : X) :
    (ρ_ X).hom.hom.hom (p.pure _ _ x p.one) = x := by
  apply (p.coord _).injective
  rw [coord_map,coord_pure,coord_one]
  have h := congrArg (fun q => applyMap q (pair _ _ (p.coord X x) baseOne))
    (right_unitality p.U X)
  rw [apply_comp,apply_comp,pair_left] at h
  exact h.symm.trans (right_pair _ _)

theorem pure_assoc (x : X) (y : Y) (z : Z) :
    (α_ X Y Z).hom.hom.hom (p.pure _ _ (p.pure _ _ x y) z) =
      p.pure _ _ x (p.pure _ _ y z) := by
  apply (p.coord _).injective
  rw [coord_map,coord_pure,coord_pure,coord_pure,coord_pure]
  have h := congrArg (fun q => applyMap q
    (pair _ _ (pair _ _ (p.coord X x) (p.coord Y y)) (p.coord Z z)))
    (associativity p.U X Y Z)
  simp only [apply_comp,pair_right] at h
  have t : applyMap (α_ (p.U.obj X) (p.U.obj Y) (p.U.obj Z)).hom
      (pair _ _ (pair _ _ (p.coord X x) (p.coord Y y)) (p.coord Z z)) =
      pair _ _ (p.coord X x) (pair _ _ (p.coord Y y) (p.coord Z z)) := assoc_pair _ _ _ _ _ _
  rw [t,pair_left] at h
  exact h

end Presentation
end CatLib.HopfAlgebroid
