/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:56:51 +08:00
-/
module

public import CatLib.TensorCategory.RegularImageConsequences
public import CatLib.TensorCategory.FiberFunctor
public import Mathlib.CategoryTheory.Linear.Yoneda

/-! # The fiber represented by the integral regular object (EGNO 6.1.14)

Use the regular projective of §6.1 with its integral multiplicities. The
regular weight on the identity functor reduces to the expansion of the
Frobenius–Perron dimension in the composition basis. This proves (6.4)
on every object, without a semisimplicity hypothesis.
-/

@[expose] public section
noncomputable section
namespace CatLib.SimpleProjectiveCovers
open CategoryTheory Limits MonoidalCategory Opposite GrothendieckRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false

universe w u
variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{w} C]
    [FiniteTensorCategory k C] [Finite (SimpleClass C)]
    (P : SimpleProjectiveCovers C) (h : P.IsIntegral k)

/-- The exact functor represented by the integral regular projective. -/
def integralFiber : C ⥤ ModuleCat.{w} k :=
  (linearCoyoneda k C).obj (op (P.integralRegularObject k h))

local notation "W" => P.integralFiber k h

instance integralFiber_additive : (W).Additive := by unfold integralFiber; infer_instance

instance integralFiber_linear : (W).Linear k := by unfold integralFiber; infer_instance

instance integralFiber_finite (X : C) : FiniteDimensional k ((W).obj X) :=
  inferInstanceAs (FiniteDimensional k (P.integralRegularObject k h ⟶ X))

/-- EGNO (6.4). Each simple dimension weights the corresponding composition
multiplicity, computed by maps from its projective cover. -/
theorem integralFiber_finrank (X : C) :
    (Module.finrank k ((W).obj X) : ℝ) = P.fpDim k X := by
  let := Fintype.ofFinite (SimpleClass C)
  refine (QuasiTensorStructure.integralRegularObject_weight k (F := 𝟭 C) P h X).trans ?_
  rw [P.fpDim_eq_dimensionCharacter k]
  change _ = (compositionPositiveBasis k).fpDim (of X)
  rw [PositiveBasis.fpDim_eq_sum_coordinates]
  refine Finset.sum_congr rfl fun i _ => ?_
  change dimensionCharacter k (of i.rep) * (Module.finrank k (P.obj i ⟶ X) : ℝ) =
    (coordinates k (of X) i : ℝ) * dimensionCharacter k (compositionBasis k i)
  rw [P.coordinates_eq_multiplicity k, Int.cast_natCast, compositionBasis_apply, mul_comm]
  rfl

theorem integralFiber_finrank_unit : Module.finrank k ((W).obj (𝟙_ C)) = 1 := by
  let := Fintype.ofFinite (SimpleClass C)
  have e := P.integralFiber_finrank k h (𝟙_ C)
  rw [P.fpDim_eq_dimensionCharacter k, of_unit, map_one] at e
  exact_mod_cast e

/-- Choose the unit identification from the one-dimensional fiber. -/
def integralFiberUnitIso : 𝟙_ (ModuleCat k) ≅ (W).obj (𝟙_ C) :=
  (LinearEquiv.ofFinrankEq k ((W).obj (𝟙_ C))
    ((Module.finrank_self k).trans (P.integralFiber_finrank_unit k h).symm)).toModuleIso

/-- Multiplicativity of (6.4) on a pair of simple classes. -/
theorem integralFiber_finrank_pair (i j : SimpleClass C) :
    Module.finrank k (P.integralRegularObject k h ⟶ i.rep ⊗ j.rep) =
      (h i).choose * (h j).choose := by
  let := Fintype.ofFinite (SimpleClass C)
  apply Nat.cast_injective (R := ℝ)
  change (Module.finrank k ((W).obj (i.rep ⊗ j.rep)) : ℝ) = _
  rw [integralFiber_finrank, Nat.cast_mul, ← (h i).choose_spec, ← (h j).choose_spec,
    P.fpDim_eq_dimensionCharacter k, P.fpDim_eq_dimensionCharacter k,
    P.fpDim_eq_dimensionCharacter k, of_tensor, map_mul]

/-- Choose a basis of the target fiber with one element per pair of source copies. -/
def integralPairBasis (i j : SimpleClass C) :
    Module.Basis (Fin (h i).choose × Fin (h j).choose) k
      (P.integralRegularObject k h ⟶ i.rep ⊗ j.rep) :=
  (Module.finBasisOfFinrankEq k _ (P.integralFiber_finrank_pair k h i j)).reindex finProdFinEquiv.symm

end CatLib.SimpleProjectiveCovers
