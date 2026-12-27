/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:27:10 +08:00
-/
module

public import CatLib.HopfAlgebra.ModuleRep.DiagonalRestriction
public import CatLib.HopfAlgebra.TensorProjections
public import CatLib.CategoryTheory.Abelian.ProjectiveRegular

/-! # Exterior tensor products over bialgebras

Representations pulled back from opposite factors commute with each
other even when neither bialgebra is cocommutative.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleRep
open CategoryTheory MonoidalCategory Hopf
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u
variable {k A B : Type u} [Field k] [Ring A] [Ring B] [Bialgebra k A] [Bialgebra k B]

section
variable (X : ModuleRep k A) (Y : ModuleRep k B)

local notation "L" => pullback k (tensorFst k A B) X
local notation "R" => pullback k (tensorSnd k A B) Y

theorem exterior_ρ (t : A ⊗[k] B) (x : X.V) (y : Y.V) :
    (tensor L R).ρ t (x ⊗ₜ[k] y) = TensorProduct.map (X.eval x) (Y.eval y) t := by
  have h := congrArg (TensorProduct.map (X.eval x) (Y.eval y)) (projections_comul k A B t)
  rw [TensorProduct.map_map] at h
  exact (tensor_ρ_apply_tmul L R t x y).trans h

def exteriorSwap : tensor L R ≅ tensor R L := by
  refine isoMk (TensorProduct.comm k X.V Y.V).toModuleIso fun t z => ?_
  change TensorProduct.comm k X.V Y.V ((tensor L R).ρ t z) =
    (tensor R L).ρ t (TensorProduct.comm k X.V Y.V z)
  induction z using TensorProduct.inductionOn with
  | add _ _ h h' => simp only [map_add, h, h']
  | tmul x y =>
    have h := congrArg (TensorProduct.map (Y.eval y) (X.eval x)) (projections_comul_swap k A B t)
    rw [TensorProduct.map_map, TensorProduct.map_comm] at h
    rw [exterior_ρ X Y, TensorProduct.comm_tmul]
    exact ((tensor_ρ_apply_tmul R L t y x).trans h).symm

end

namespace Diagonal
variable (k A B)

local notation "F" => restrict k (tensorFst k A B)
local notation "G" => restrict k (tensorSnd k A B)

def exteriorComm (X : Diagonal k A) (Y : Diagonal k B) :
    (F).obj X ⊗ (G).obj Y ≅ (G).obj Y ⊗ (F).obj X :=
  let e := restrictRepIso k (tensorFst k A B) X
  let f := restrictRepIso k (tensorSnd k A B) Y
  (toModule k _).mapIso (tensorIso e f ≪≫
    exteriorSwap ((ofModule k A).obj X) ((ofModule k B).obj Y) ≪≫ (tensorIso f e).symm)

def regularVectorEquiv : A ≃ₗ[k] ((ofModule k A).obj (ModuleCat.of A A)).V where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := Algebra.smul_def r x

/-- The exterior product of two regular modules is regular. -/
def exteriorRegular :
    (show Diagonal k (A ⊗[k] B) from ModuleCat.of (A ⊗[k] B) (A ⊗[k] B)) ≅
      (F).obj (ModuleCat.of A A) ⊗ (G).obj (ModuleCat.of B B) := by
  let X := (ofModule k A).obj (ModuleCat.of A A)
  let Y := (ofModule k B).obj (ModuleCat.of B B)
  let L := pullback k (tensorFst k A B) X
  let R := pullback k (tensorSnd k A B) Y
  let e := restrictRepIso k (tensorFst k A B) (ModuleCat.of A A)
  let f := restrictRepIso k (tensorSnd k A B) (ModuleCat.of B B)
  refine Iso.trans ?_ ((toModule k _).mapIso (tensorIso e f).symm)
  let a := regularVectorEquiv k A
  let b := regularVectorEquiv k B
  let V := (toModule k _).obj (tensor L R)
  let t := LinearMap.toSpanSingleton (A ⊗[k] B) V (a 1 ⊗ₜ[k] b 1)
  let l : (A ⊗[k] B) →ₗ[k] (tensor L R).V := {
    toFun := t
    map_add' := t.map_add
    map_smul' := fun r x => by
      rw [Algebra.smul_def, ← smul_eq_mul, t.map_smul]
      change (tensor L R).ρ (algebraMap k (A ⊗[k] B) r) _ = _
      rw [(tensor L R).ρ.commutes]
      rfl }
  have eq : l = (TensorProduct.congr a b).toLinearMap := by
    apply TensorProduct.ext'
    intro x y
    change (tensor L R).ρ (x ⊗ₜ[k] y) (a 1 ⊗ₜ[k] b 1) = a x ⊗ₜ[k] b y
    rw [exterior_ρ X Y, TensorProduct.map_tmul]
    change a (x * 1) ⊗ₜ[k] b (y * 1) = _
    rw [mul_one, mul_one]
  have bij : Function.Bijective t :=
    show Function.Bijective l from eq ▸ (TensorProduct.congr a b).bijective
  exact (LinearEquiv.ofBijective t bij).toModuleIso

/-- External tensor products preserve finite projectives in both variables. -/
theorem projective_exterior (X : Diagonal k A) (Y : Diagonal k B)
    [Projective X] [Projective Y]
    [FiniteDimensional k ((forget k A).obj X)] [FiniteDimensional k ((forget k B).obj Y)] :
    Projective ((F).obj X ⊗ (G).obj Y) := by
  let X' : ModuleCat.{u} A := X
  let Y' : ModuleCat.{u} B := Y
  have : Module.Finite k X' := inferInstanceAs (FiniteDimensional k ((forget k A).obj X))
  have : Module.Finite k Y' := inferInstanceAs (FiniteDimensional k ((forget k B).obj Y))
  let := Module.Finite.of_restrictScalars_finite k A X'
  let := Module.Finite.of_restrictScalars_finite k B Y'
  let L : ModuleCat.{u} A ⥤ Diagonal k (A ⊗[k] B) := (F) ⋙ tensorRight ((G).obj Y)
  let R : ModuleCat.{u} B ⥤ Diagonal k (A ⊗[k] B) :=
    (G) ⋙ tensorLeft ((F).obj (ModuleCat.of A A))
  have : L.Additive := inferInstanceAs ((F) ⋙ tensorRight ((G).obj Y)).Additive
  have : R.Additive := inferInstanceAs
    ((G) ⋙ tensorLeft ((F).obj (ModuleCat.of A A))).Additive
  refine projective_map_of_regular L (projective_map_of_regular R ?_ Y') X'
  exact Projective.of_iso (exteriorRegular k A B)
    (inferInstanceAs (Projective (ModuleCat.of (A ⊗[k] B) (A ⊗[k] B))))

end Diagonal
end CatLib.ModuleRep
