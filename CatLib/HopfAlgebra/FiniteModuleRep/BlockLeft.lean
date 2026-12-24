/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:35:02 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.BlockCover
public import CatLib.HopfAlgebra.FiniteModuleRep.ExteriorGenerator
public import CatLib.TensorCategory.Semisimple.SimpleTensorUnit

/-! # The principal block as a left-module summand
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
namespace Diagonal
local notation "B" => H ⊗[k] H
local notation "l₀" => (Algebra.TensorProduct.includeLeft : H →ₐ[k] B)
local notation "J" => FiniteModuleRep.unit k H
local notation "I" => FiniteModuleRep.unit k (B)
local notation "A" => regularBimodule k H
local notation "Q" => (restrict k (l₀))
local notation "E" => augmentation k H
local notation "𝜀" => counit (R := k)
open Module
variable {X : FiniteModuleRep k (H ⊗[k] H)}
  (r : Retract X (regularBimodule k H))
local notation "X₀" => CategoryTheory.Functor.obj (Q) X
local notation "A₀" => CategoryTheory.Functor.obj (Q) (A)
local notation "w₀" => leftIso k H

omit [FiniteDimensional k H] in
def leftUnit : (Q).obj (I) ≅ J :=
  isoMk (X := (Q).obj (I)) (Y := J) (Iso.refl (ModuleCat.of k k)) (by
    intro a x
    change k at x
    change 𝜀 (a ⊗ₜ[k] (1 : H)) * x = 𝜀 a * x
    rw [TensorProduct.counit_tmul, Bialgebra.counit_one, one_smul])

def leftAugmentation : A₀ ⟶ J := (Q).map (E) ≫ (leftUnit k H).hom

local notation "E₀" => leftAugmentation k H

theorem left_scalar (g : A₀ ⟶ J) : ∃ c : k, c • (E₀) = g := by
  refine ⟨g.hom.hom (1 : H), ?_⟩
  apply (cancel_epi (w₀).inv).mp
  apply QuantumDouble.eq_of_regular k H
  change (show k from g.hom.hom (1 : H)) * (show k from (E).hom.hom (1 : H)) =
    g.hom.hom (1 : H)
  rw [augmentation_apply, Bialgebra.counit_one, mul_one]

theorem left_part_scalar (f : X₀ ⟶ J) :
    ∃ c : k, c • ((Q).map r.i ≫ E₀) = f := by
  obtain ⟨c, hc⟩ := left_scalar k H ((Q).map r.r ≫ f)
  exact ⟨c, by rw [← Linear.comp_smul, hc, ← assoc,
    ← CategoryTheory.Functor.map_comp, r.retract, CategoryTheory.Functor.map_id, id_comp]⟩

include r in
theorem left_projective : Projective (X₀) := by
  let : Projective (A₀) := projective_of_bijective_eval (P := A₀) (p := (1 : H)) (by
    have h : (A₀).eval (1 : H) = (LinearMap.id : H →ₗ[k] H) := by
      apply LinearMap.ext
      intro a
      change (A).ρ (a ⊗ₜ[k] 1) (1 : H) = a
      rw [regularBimodule_tmul, antipode_one, mul_one, mul_one]
    rw [h]
    exact Function.bijective_id)
  exact (r.map (Q)).projective

theorem left_nonzero : (Q).map r.i ≫ E₀ ≠ 0 ↔ r.i ≫ E ≠ 0 := by
  rw [leftAugmentation, ← assoc, ← CategoryTheory.Functor.map_comp]
  constructor
  · intro n h
    exact n (by rw [h, CategoryTheory.Functor.map_zero, zero_comp])
  · intro n h
    apply n
    apply (Q).map_injective
    apply (cancel_mono (leftUnit k H).hom).mp
    rw [h, CategoryTheory.Functor.map_zero, zero_comp]

end Diagonal

end CatLib.FiniteModuleRep
