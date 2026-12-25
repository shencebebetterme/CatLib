/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:31:39 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Galois.Recovery
public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Galois.Transport


/-! # Reconstruction at an arbitrary regular generator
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

variable (k) (e : H ≃ₗ[H] V)

/-- The tensor obtained by evaluating the coproduct at the chosen generator. -/
def value : T₂ := (onBoth k e).symm (comul (R := k) (e 1))

theorem value_unit (h : ModuleCoalgebra k H V) :
    Function.Bijective (galoisMap k H V) ↔ IsUnit (value k e) :=
  (transfer_bijective k e).symm.trans (galois_iff ((transfer_equivariant k e).mpr h))

/-- Recover a twist from a regular Galois module coalgebra on any carrier. -/
def solution (h : ModuleCoalgebra k H V) (p : Function.Bijective (galoisMap k H V)) :
    Solution k H :=
  recover ⟨transfer k e, (transfer_equivariant k e).mpr h, (transfer_bijective k e).mpr p⟩

variable (h : ModuleCoalgebra k H V) (p : Function.Bijective (galoisMap k H V))

theorem solution_inv : (solution k e h p).val.inv = value k e := rfl

theorem solution_comul (a : H) :
    comul (R := k) (e a) = onBoth k e (Δ a * (solution k e h p).val.inv) := by
  rw [← transfer_comul k e a]
  exact congrArg (onBoth k e) (LinearMap.congr_fun
    (eq_right ((transfer_equivariant k e).mpr h)) a)

theorem solution_counit (a : H) :
    counit (R := k) (e a) = (weight (solution k e h p).val).val * ε a :=
  counit_regular ⟨transfer k e, (transfer_equivariant k e).mpr h,
    (transfer_bijective k e).mpr p⟩ a

include e h p in
/-- Compatibility of the counit follows from the hypotheses on the coproduct. -/
theorem counit_smul (a : H) (v : V) :
    counit (R := k) (a • v) = ε a * counit (R := k) v := by
  obtain ⟨b,rfl⟩ := e.surjective v
  rw [← e.map_smul, smul_eq_mul, solution_counit k e h p, solution_counit k e h p, map_mul,
    mul_left_comm]

/-- The construction is independent of any freeness of the ground module.
The isomorphism is required only over H itself. -/
theorem reconstruction :
    ModuleCoalgebra k H V ∧ Function.Bijective (galoisMap k H V) ↔
    ∃! x : Solution k H, ∀ a, comul (R := k) (e a) = onBoth k e (Δ a * x.val.inv) := by
  constructor
  · rintro ⟨u,t⟩
    refine ⟨solution k e u t,solution_comul k e u t,fun y hy => ?_⟩
    have f := (onBoth k e).injective ((hy 1).symm.trans (solution_comul k e u t 1))
    rw [map_one, one_mul, one_mul] at f
    exact Subtype.ext (inv_injective (Units.ext f))
  · rintro ⟨x,hx,_⟩
    have q : (transfer k e).comul = right x.val.inv := by
      apply LinearMap.ext
      intro a
      exact (onBoth k e).injective ((transfer_comul k e a).trans (hx a))
    rw [← transfer_equivariant k e, ← transfer_bijective k e, q]
    exact ⟨right_equivariant _,galois _⟩

end CatLib.ModuleObjects.Diagonal.Bar.Galois
