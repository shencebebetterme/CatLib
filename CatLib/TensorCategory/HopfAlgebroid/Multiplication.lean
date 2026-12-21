/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:00:15 +08:00
-/
module

public import CatLib.TensorCategory.HopfAlgebroid.Takeuchi
public import CatLib.CategoryTheory.Abelian.FiniteWattsSpan

/-! # Multiplication in the Takeuchi image

We use arbitrary expansions in pure tensors. The expansion of Δ(a)Δ(b)
is independent of the choices since its value is Δ(ab).
-/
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

def simpleTensor (x : A × A) : (H ⊗ H).V :=
  pair (H) (H) (p.coord (G) x.1) (p.coord (G) x.2)

def total (l : List (A × A)) : (H ⊗ H).V := (l.map p.simpleTensor).sum

section
omit [MonoidalCategory (FGModuleCat.{u} A)] [p.U.Monoidal]

theorem expansion (z : (H ⊗ H).V) : ∃ l, p.total l = z := by
  obtain ⟨l,rfl⟩ := pair_sum (H) (H) z
  refine ⟨l.map fun x => ((p.coord (G)).symm x.1, (p.coord (G)).symm x.2),?_⟩
  simp [total,simpleTensor,Function.comp_def]

theorem shift_simple (x y : A × A) :
    applyMap (p.shift y.1 y.2) (p.simpleTensor x) = p.simpleTensor (x*y) := by
  unfold simpleTensor shift applyMap
  rw [pair_map,← coord_map,← coord_map]
  rfl

theorem shift_sum (l : List (A × A)) (y : A × A) :
    p.total (l.map (· * y)) = applyMap (p.shift y.1 y.2) (p.total l) := by
  induction l with
  | nil => exact (map_zero (p.shift y.1 y.2).hom.hom.hom).symm
  | cons x l ih =>
    change p.simpleTensor (x*y) + p.total (l.map (· * y)) =
      (p.shift y.1 y.2).hom.hom.hom (p.simpleTensor x + p.total l)
    rw [ih,map_add,← shift_simple]

theorem sum_append (l m : List (A × A)) : p.total (l ++ m) = p.total l + p.total m := by
  rw [total,List.map_append,List.sum_append]
  rfl

end

theorem product_action {a : A} {l : List (A × A)} (h : p.total l = p.delta a)
    (m : List (A × A)) :
    p.total (m.flatMap fun y => l.map (· * y)) =
      p.tensorCoord (G) (G) (a • (p.tensorCoord (G) (G)).symm (p.total m)) := by
  induction m with
  | nil =>
    have z : p.total [] = 0 := rfl
    rw [List.flatMap_nil,z,map_zero,smul_zero,map_zero]
  | cons y m ih =>
    have e : (p.tensorCoord (G) (G)).symm (p.simpleTensor y) = p.pure (G) (G) y.1 y.2 :=
      (AddEquiv.symm_apply_eq _).mpr (p.tensorCoord_pure (X := G) (Y := G) y.1 y.2).symm
    have z : p.total (y :: m) = p.simpleTensor y + p.total m := rfl
    rw [List.flatMap_cons,sum_append,shift_sum,h,ih,z,map_add,e,smul_add,map_add,shift,
      delta_action]

/-- The componentwise product of any two expansions computes the coproduct
of the product. -/
theorem delta_mul {a b : A} {l m : List (A × A)} (h : p.total l = p.delta a)
    (j : p.total m = p.delta b) :
    p.total (m.flatMap fun y => l.map (· * y)) = p.delta (a*b) := by
  rw [product_action p h,j,delta_apply,AddEquiv.symm_apply_apply,delta_apply,mul_smul]

end Presentation
end CatLib.HopfAlgebroid
