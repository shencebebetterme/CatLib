/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:36:29 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Outer.Kernel
public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.RelativeOne


/-! # Gauge-trivial cocycles on the forgetful functor
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar.Outer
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
local notation "ι" => BialgHom.id k H
local notation "A" => units (algebra k H)
local notation "B" => units (invariants (BialgHom.id k H))
local notation "j" => embed (BialgHom.id k H)

variable (k)

/-- The two-cochain of a conjugating unit in forgetful coordinates. -/
def ambient (a : Hˣ) : (A).obj ⦋2⦌ := binaryUnit k H (defect k a)

variable {k}

theorem ambient_eq (a : Hˣ) :
    ambient k a = product A (evens 1) (unaryUnit k H a) *
      (product A (odds 1) (unaryUnit k H a))⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  change ambient k a * ((A).δ 1 (unaryUnit k H a) * 1) =
    (A).δ 0 (unaryUnit k H a) * ((A).δ 2 (unaryUnit k H a) * 1)
  rw [mul_one, mul_one]
  apply Units.ext
  change binary k H (defect k a).val * (show (power k H 2) from
    (algebra k H).δ 1 (unary k H a.val)) =
    (algebra k H).δ 0 (unary k H a.val) * (algebra k H).δ 2 (unary k H a.val)
  rw [unary_product, unary_one]
  erw [← map_mul]
  exact congrArg (binary k H) (congrArg Units.val (defect_cancel (k := k) a))

theorem ambient_gauge (b : (A).obj ⦋2⦌) :
    Gauge A 1 b ↔ ∃ a : Hˣ, ambient k a = b := by
  unfold Gauge
  rw [(unaryUnit k H).surjective.exists]
  refine exists_congr fun a => ?_
  rw [ambient_eq, mul_one, mul_inv_eq_iff_eq_mul]

theorem ambient_cycle (a : Hˣ) : Cycle A (ambient k a) :=
  gauge_cycle (groupComm k H) (le_refl 1) (cycle_one _ 2) ((ambient_gauge _).mpr ⟨a,rfl⟩)

theorem ambient_mem (a : Hˣ) :
    (∃ t, (j).app ⦋2⦌ t = ambient k a) ↔ a ∈ lifts k H :=
  (in_embed ι (n := 2) (ambient k a)).trans (defect_invariant a)

theorem unary_mem (a : Hˣ) :
    (∃ t, (j).app ⦋1⦌ t = unaryUnit k H a) ↔ ∀ b, Commute b a.val :=
  (in_embed ι (n := 1) (unaryUnit k H a)).trans (unary_invariant ι a.val)

end CatLib.ModuleObjects.Diagonal.Bar.Outer
