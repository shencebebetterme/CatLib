/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:29:46 +08:00
-/
module

public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # Finite decomposition of the identity for a projective module
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
  {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [Linear k C] [Linear k D]

/-- A finite family whose associated rank-one operators sum to the identity.
No linear independence is required. -/
structure DualFamily (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] where
  n : ℕ
  vector : Fin n → V
  coord : Fin n → V →ₗ[k] k
  total (x : V) : ∑ i, coord i x • vector i = x

namespace DualFamily

variable (k V) in
def ofProjective [Module.Finite k V] [Module.Projective k V] : DualFamily k V := by
  classical
  exact Classical.choice (by
    obtain ⟨n,f,g,_,_,h⟩ := Module.Finite.exists_comp_eq_id_of_projective k V
    refine ⟨⟨n, fun i => f (Pi.single i 1), fun i => (LinearMap.proj i).comp g, ?_⟩⟩
    intro x
    change ∑ i, g x i • f (Pi.single i 1) = x
    simp_rw [← map_smul, ← map_sum]
    have e : ∑ i, g x i • Pi.single i (1 : k) = g x := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [e]
    exact DFunLike.congr_fun h x)

variable (p : DualFamily k V)

theorem sum {W : Type*} [AddCommGroup W] [Module k W] (f : V →ₗ[k] W) (x : V) :
    ∑ i, p.coord i x • f (p.vector i) = f x := by
  simp_rw [← map_smul, ← map_sum, p.total]

end DualFamily

end CatLib.ModuleObjects
