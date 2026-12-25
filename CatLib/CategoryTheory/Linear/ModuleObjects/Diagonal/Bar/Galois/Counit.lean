/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:29:07 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Galois.Coalgebra


/-! # Uniqueness of the counit and reconstruction from a coproduct
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar.Galois
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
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

section
variable {V : Type*} [AddCommGroup V] [Module k V]

/-- The two counit axioms determine the counit uniquely. -/
theorem counit_unique (d : V →ₗ[k] V ⊗[k] V) (p q : V →ₗ[k] k)
    (hp : ∀ a, p.rTensor V (d a) = 1 ⊗ₜ[k] a)
    (hq : ∀ a, q.lTensor V (d a) = a ⊗ₜ[k] 1) : p = q := by
  have e (t : V ⊗[k] V) : q.lTensor k (p.rTensor V t) = p.rTensor k (q.lTensor V t) := by
    induction t using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  apply LinearMap.ext
  intro a
  have h := e (d a)
  rw [hp, hq, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul] at h
  have r := congrArg (TensorProduct.lid k k) h.symm
  simpa using r

/-- It suffices to compare the coproducts of two coalgebra structures. -/
theorem coalgebra_ext (c d : Coalgebra k V) (h : c.comul = d.comul) : c = d := by
  have t : c.counit = d.counit := counit_unique c.comul c.counit d.counit
    (fun a => LinearMap.congr_fun c.rTensor_counit_comp_comul a)
    (fun a => by rw [h]; exact LinearMap.congr_fun d.lTensor_counit_comp_comul a)
  cases c with | @mk c _ _ _ =>
  cases d with | @mk d _ _ _ =>
  cases c
  cases d
  cases h
  cases t
  rfl

end

end CatLib.ModuleObjects.Diagonal.Bar.Galois
