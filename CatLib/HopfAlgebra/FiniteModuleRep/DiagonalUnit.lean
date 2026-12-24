/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:31:34 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.DiagonalAdjunction
public import CatLib.HopfAlgebra.FiniteModuleRep.TensorCategory

/-! # The diagonal action on the regular bimodule
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
open Coalgebra WithConv HopfAlgebra YetterDrinfeld
open scoped RingTheory.LinearMap ModuleCat
local notation "L" => regular k H
namespace Diagonal
local notation "B" => H ⊗[k] H
local notation "T" => FiniteModuleRep k (B)
local notation "δ₀" => Bialgebra.comulAlgHom k H
local notation "U" => restrict k (δ₀)
local notation "L₀" => rightRegular k H
local notation "J" => FiniteModuleRep.unit k H
local notation "I" => FiniteModuleRep.unit k (B)
local notation "I₀" => CategoryTheory.Functor.obj (U) (I)
local notation "𝜀" => counit (R := k)

omit [FiniteDimensional k H] in
theorem diagonal_counit (b : H) : 𝜀 (comul (R := k) b) = 𝜀 b := by
  let r := ℛ k b
  have t := congrArg (counit (R := k)) (Coalgebra.sum_counit_smul r)
  rw [← r.eq, map_sum]
  simpa only [map_sum, map_smul, TensorProduct.counit_tmul, smul_eq_mul, mul_comm] using t

/-- Restriction takes the trivial representation to the trivial representation. -/
def unitIso : I₀ ≅ J :=
  isoMk (X := I₀) (Y := J) (Iso.refl (ModuleCat.of k k)) (by
    intro b x
    change k at x
    change 𝜀 (comul (R := k) b) * x = 𝜀 b * x
    rw [diagonal_counit])

/-- The regular bimodule as a representation of the tensor square.
The second left action is right multiplication via the antipode. -/
def regularBimodule : T where
  V := ModuleCat.of k H
  finite := inferInstanceAs (FiniteDimensional k H)
  ρ := Algebra.TensorProduct.lift (L).ρ (L₀).ρ (by
    intro a b
    apply LinearMap.ext
    intro x
    exact (mul_assoc a x (antipode k b)).symm)

local notation "A" => regularBimodule k H

theorem regularBimodule_tmul (a b x : H) :
    (A).ρ (a ⊗ₜ[k] b) x = a * x * antipode k b := by
  unfold regularBimodule
  dsimp only
  rw [Algebra.TensorProduct.lift_tmul, mul_assoc]
  rfl

theorem regularBimodule_one (b : H) :
    (A).ρ (comul (R := k) b) (1 : H) = 𝜀 b • (1 : H) := by
  let r := ℛ k b
  rw [← r.eq, map_sum, LinearMap.sum_apply]
  exact (Finset.sum_congr rfl fun i _ =>
    (regularBimodule_tmul k H _ _ _).trans (by rw [mul_one])).trans (sum_mul_antipode_eq_smul r)

/-- The invariant vector one under the diagonal action. -/
def invariant : I₀ ⟶ (U).obj (A) where
  hom := ModuleCat.ofHom (LinearMap.toSpanSingleton k H (1 : H))
  comm b s := by
    change k at s
    change (𝜀 (comul (R := k) b) * s) • (1 : H) =
      (A).ρ (comul (R := k) b) (s • (1 : H))
    rw [diagonal_counit, map_smul, regularBimodule_one, mul_comm, mul_smul]

end Diagonal

end CatLib.FiniteModuleRep
