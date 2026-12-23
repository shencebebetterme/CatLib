/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 15:55:26 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.Scalar

/-! # The left center acts by scalars on powers -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

section
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)]
    (X : C) (comm : ∀ i j : SimpleClass C, fusionClassBasis k i * fusionClassBasis k j =
      fusionClassBasis k j * fusionClassBasis k i)
local notation "S" => powerClasses k (X ⊗ Xᘁ)
local notation "P" => tensorPowerObject X

include comm in
theorem powerClasses.dual_mul_power (n : ℕ) :
    (S).property (((P) n)ᘁ ⊗ (P) n) := by
  induction n with
  | zero => exact ObjectProperty.prop_tensor ((S).rightDual_mem (S).isTensor.unit) (S).isTensor.unit
  | succ n ih =>
    let Y := (P) n
    have e : fusionObjectClass k ((X ⊗ Y)ᘁ ⊗ (X ⊗ Y)) =
        fusionObjectClass k ((Yᘁ ⊗ Y) ⊗ (X ⊗ Xᘁ)) := by
      rw [fusionObjectClass_tensor,fusionObjectClass_iso k (rightDualTensorIso X Y)]
      simp only [fusionObjectClass_tensor,mul_assoc]
      rw [fusionMatrixAlgebra_comm k comm (fusionObjectClass k Xᘁ),
        fusionMatrixAlgebra_comm k comm (fusionObjectClass k X) (fusionObjectClass k Y)]
      simp only [mul_assoc]
    intro i hi
    have tY : (S).property ((Yᘁ ⊗ Y) ⊗ (X ⊗ Xᘁ)) :=
      ObjectProperty.prop_tensor ih (powerClasses.mem k (X ⊗ Xᘁ))
    apply tY i
    apply (Module.finrank_pos_iff_exists_ne_zero (R := k)).mp
    have t := congrArg (fun z => (fusionClassBasis (C := C) k).repr z i) e
    have coord (Z : C) : (fusionClassBasis k).repr (fusionObjectClass k Z) i =
        (Module.finrank k (i.rep ⟶ Z) : ℤ) := fusionObjectClass_coord k Z i
    simp only [coord,Int.natCast_inj] at t
    rw [← t]
    exact Module.finrank_pos_iff_exists_ne_zero.mpr hi

end

namespace FiniteModuleRep
open Coalgebra LeftCoideal
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

/-- The left center is the left kernel of the action on endomorphisms. -/
def leftCenter (X : FiniteModuleRep k H) : Subalgebra k H := leftKernel (X ⊗ dual X)

variable [IsAlgClosed k] [FiniteDimensional k H] [IsSemisimpleRing H]
local instance : RigidCategory (FiniteModuleRep k H) := rigidCategory (finite_antipode_bijective k H)
attribute [local instance] semisimpleFusion

theorem leftKernel.antitone {M N : FiniteModuleRep k H}
    (h : tensorSerreClosure (fun Y => Y = M) N) : leftKernel M ≤ leftKernel N := by
  intro a ha
  apply leftKernel.leg_iff.mpr
  intro f n
  rw [(leftKernel.generated_iff M N).mp h _ (leftKernel.coideal ha f),leg_counit]

variable [Fintype (SimpleClass (FiniteModuleRep k H))]

theorem leftCenter.scalar_power (X : FiniteModuleRep k H)
    (comm : ∀ i j : SimpleClass (FiniteModuleRep k H), fusionClassBasis k i * fusionClassBasis k j =
      fusionClassBasis k j * fusionClassBasis k i) {a : H} (h : a ∈ leftCenter X) (n : ℕ) :
    ∃ z : k, (tensorPowerObject X n).ρ a = z • 1 := by
  apply leftKernel.scalar
  have t := powerClasses.dual_mul_power k X comm n
  rw [powerClasses.property_eq] at t
  exact leftKernel.antitone t h

end FiniteModuleRep
end CatLib
