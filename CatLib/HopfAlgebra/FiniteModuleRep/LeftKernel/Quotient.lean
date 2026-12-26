/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 15:48:33 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.Generation
public import CatLib.HopfAlgebra.HigherIndicators.Generated

/-! # The quotient by the augmentation ideal of the left kernel -/

@[expose] public section
noncomputable section
namespace CatLib.HopfImage
open CategoryTheory Coalgebra FiniteModuleRep
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
universe u
variable (k : Type u) {H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H] [IsAlgClosed k]
    [Fintype (SimpleClass (FiniteModuleRep k H))]
local notation "C" => FiniteModuleRep k H
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid
local instance quotientFusion : FusionCategory k (C) := semisimpleFusion k H
variable (X : FiniteModuleRep k H)
local notation "S" => generated k X
local notation "Q" => quotient k (S)
local notation "e" => leftKernel.projector (S)

theorem generated_eq : generated k X = powerClasses k X := rfl

theorem quotient_scalar {a : H} (h : a ∈ leftKernel X) :
    (Q) a = algebraMap k (image k (S)) (counit (R := k) a) := by
  rw [← AlgHomClass.commutes (Q)]
  apply quotient_ext
  intro i hi
  rw [AlgHom.commutes]
  exact LinearMap.ext (leftKernel.acts_of_generated h (((S).simple_rep i).mpr hi))

/-- Multiplication by the support idempotent discards exactly the blocks
outside the generated subcategory. -/
theorem quotient_zero (a : H) : (Q) a = 0 ↔ a * (e) = 0 := by
  constructor
  · intro h
    apply (simpleBlocks k H).injective
    funext i
    apply LinearMap.ext
    intro x
    rw [simpleBlocks_apply,map_mul,Module.End.mul_apply,leftKernel.projector_apply,
      simpleSupportProjector_rep,map_zero]
    split
    next hi =>
      let Y : (S).Category := ⟨i.rep,((S).simple_rep _).mpr hi⟩
      have t := quotient_apply k (S) a Y
      rw [h] at t
      change 0 = i.rep.ρ a at t
      rw [← t]; rfl
    next =>
      change i.rep.ρ a 0 = 0
      exact map_zero _
  intro h
  rw [← map_zero (Q)]
  apply quotient_ext
  intro i hi
  have w := congrArg i.rep.ρ h
  rw [map_mul,show i.rep.ρ (e) = 1 from
    LinearMap.ext ((leftKernel.fixed_iff _ _).mpr (((S).simple_rep _).mpr hi)),mul_one] at w
  exact w

/-- The projection to the Hopf image has kernel H L⁺ for L the left kernel.
In fact one element of L⁺ works simultaneously for all elements of the ideal. -/
theorem quotient_ideal :
    ∃ b ∈ leftKernel X, counit (R := k) b = 0 ∧
      ∀ a : H, (Q) a = 0 ↔ ∃ x : H, a = x * b := by
  have h : 1 - (e) ∈ leftKernel X :=
    (leftKernel X).sub_mem (one_mem _) (leftKernel.projector_mem _ (mem k X))
  have z : counit (R := k) (1 - (e)) = 0 := by
    rw [map_sub,Bialgebra.counit_one,leftKernel.counit_projector,sub_self]
  refine ⟨_,h,z,fun a => ⟨fun p => ⟨a,?_⟩,?_⟩⟩
  · rw [mul_sub,mul_one,(quotient_zero k X a).mp p,sub_zero]
  · rintro ⟨x,rfl⟩
    rw [map_mul,quotient_scalar k X h,z,map_zero,mul_zero]

theorem quotient_augmentation (a : H) :
    (Q) a = 0 ↔ ∃ (x b : H), b ∈ leftKernel X ∧ counit (R := k) b = 0 ∧ a = x * b := by
  obtain ⟨b,h,z,w⟩ := quotient_ideal k X
  constructor
  · intro t
    obtain ⟨x,hx⟩ := (w a).mp t
    exact ⟨x,b,h,z,hx⟩
  rintro ⟨x,c,hc,t,rfl⟩
  rw [map_mul,quotient_scalar k X hc,t,map_zero,mul_zero]

end CatLib.HopfImage
