/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:32:19 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Galois.Generator
public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Classes


/-! # Changing the regular generator gives the gauge equation
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar.Galois
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k H : Type u} [CommRing k] [Ring H] [HopfAlgebra k H]
open CatLib.TensorNerve Coalgebra
local notation "𝒱" => Ground k
local notation "𝒞" => ModuleObjects k H (Ground k)
local notation "U" => forget k H (Ground k)
open SimplexCategory Simplicial
variable {l m n : ℕ}
open CatLib.Cosimplicial
local notation "T₂" => H ⊗[k] H
local notation "T₃" => H ⊗[k] (H ⊗[k] H)
local notation "Δ" => Bialgebra.comulAlgHom k H
local notation "ε" => Bialgebra.counitAlgHom k H
variable {V : Type*} [AddCommGroup V] [Module k V] [Module H V] [IsScalarTower k H V]
variable [Coalgebra k V]

variable (k) (e f : H ≃ₗ[H] V) (a : Hˣ)

/-- All changes of the regular generator are given by right multiplication. -/
def move : H ≃ₗ[H] V := (a.mulRightLinearEquiv H).trans e

theorem move_apply (b : H) : move e a b = e (b*a.val) := rfl

theorem exists_move : ∃ a : Hˣ, f = move e a := by
  let d := f.trans e.symm
  have t (x : H) : d x = x * d 1 := by
    simpa only [smul_eq_mul, mul_one] using d.map_smul x 1
  have u : IsUnit (d 1) := IsUnit.isUnit_iff_mulRight_bijective.mpr
    ((funext t : ⇑d = _ ) ▸ d.bijective)
  refine ⟨u.unit,LinearEquiv.ext fun x => ?_⟩
  exact (e.apply_symm_apply (f x)).symm.trans (congrArg e (t x))

omit [Coalgebra k V] in
theorem move_both (t : T₂) :
    onBoth k (move e a) t = onBoth k e (t * (square k H a).val) := by
  induction t using TensorProduct.inductionOn with
  | tmul b c =>
    rw [square_apply, Algebra.TensorProduct.tmul_mul_tmul, onBoth_tmul, onBoth_tmul]
    rfl
  | add x y hx hy => rw [map_add, add_mul, map_add, hx, hy]

variable {k}

theorem gauge_inv_iff (x y : (T₂)ˣ) :
    Δ a.val * x.inv = y.inv * (square k H a).val ↔
    (a.val ⊗ₜ[k] a.val) * x.val = y.val * Δ a.val := by
  constructor
  · intro h
    have t := congrArg (fun z => y.val * z * x.val) h
    simp only [← mul_assoc, y.val_inv, one_mul] at t
    rw [mul_assoc, x.inv_val, mul_one] at t
    exact t.symm
  · intro h
    have t := congrArg (fun z => y.inv * z * x.inv) h
    simp only [← mul_assoc, y.inv_val, one_mul] at t
    rw [mul_assoc, x.val_inv, mul_one] at t
    exact t.symm

variable (h : ModuleCoalgebra k H V) (p : Function.Bijective (galoisMap k H V))

theorem change_generator :
    (a.val ⊗ₜ[k] a.val) * (solution k e h p).val.val =
      (solution k (move e a) h p).val.val * Δ a.val := by
  apply (gauge_inv_iff a _ _).mp
  apply (onBoth k e).injective
  rw [← solution_comul, ← move_both]
  have t := solution_comul k (move e a) h p 1
  rw [move_apply, one_mul, map_one, one_mul] at t
  exact t

/-- Compute the class on tensor powers using any regular generator. -/
def classAt : H₂ k H :=
  classes k H (Cosimplicial.classOf (groupComm k H) (le_refl 1)
    ⟨binaryUnit k H (solution k e h p).val, (binary_cycle _).mpr (solution k e h p).property⟩)

theorem classAt_eq : classAt e h p = classAt f h p := by
  obtain ⟨u,rfl⟩ := exists_move e f
  apply congrArg (classes k H)
  rw [classOf_eq]
  exact (binary_gauge _ _).mpr ⟨u,change_generator e u h p⟩

theorem generator_normal :
    Normalized k (solution k e h p).val ↔ counit (R := k) (e 1) = 1 := by
  rw [normalized_iff_weight _ (solution k e h p).property,
    solution_counit k e h p, map_one, mul_one]
  exact ⟨congrArg Units.val, fun q => Units.ext q⟩

include e h p in
theorem exists_normal_generator :
    ∃ f : H ≃ₗ[H] V, counit (R := k) (f 1) = 1 := by
  let u := weight (solution k e h p).val
  refine ⟨move e (Units.map (algebraMap k H).toMonoidHom u⁻¹), ?_⟩
  rw [move_apply, one_mul, solution_counit k e h p]
  change u.val * ε (algebraMap k H u.inv) = 1
  rw [AlgHom.commutes]
  exact u.val_inv

end CatLib.ModuleObjects.Diagonal.Bar.Galois
