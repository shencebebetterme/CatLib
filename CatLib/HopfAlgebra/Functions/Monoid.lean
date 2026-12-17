/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:11:07 +08:00
-/
module

public import CatLib.HopfAlgebra.Functions.Characters
public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-! # The antipode criterion for functions and monoid algebras (EGNO 5.3.13) -/

@[expose] public section
noncomputable section
namespace CatLib
open HopfAlgebra WithConv
open scoped CatLib.FiniteFunctions
set_option backward.isDefEq.respectTransparency false

/-- A fixed bialgebra admits an antipode when the identity is invertible for
convolution. This condition keeps all the original bialgebra operations. -/
def AdmitsAntipode (k A : Type*) [Field k] [Ring A] [Bialgebra k A] : Prop :=
  IsUnit (toConv (LinearMap.id : A →ₗ[k] A))

theorem admitsAntipode (k A : Type*) [Field k] [Ring A] [HopfAlgebra k A] :
    AdmitsAntipode k A :=
  ⟨⟨toConv LinearMap.id, toConv (antipode k), LinearMap.id_mul_antipode,
    LinearMap.antipode_mul_id⟩, rfl⟩

/-- The convolution inverse gives the antipode on the original bialgebra. -/
@[instance_reducible] def AdmitsAntipode.hopfAlgebra {k A : Type*} [Field k] [Ring A]
    [Bialgebra k A] (h : AdmitsAntipode k A) : HopfAlgebra k A where
  antipode := (↑h.unit⁻¹ : WithConv (A →ₗ[k] A)).ofConv
  mul_antipode_rTensor_comul := congrArg ofConv h.unit.inv_val
  mul_antipode_lTensor_comul := congrArg ofConv h.unit.val_inv

namespace FiniteFunctions
variable (k M : Type*) [Field k] [Monoid M]

/-- EGNO 5.3.13. The bialgebra of functions on a finite monoid has an antipode
if and only if the monoid is a group. Under this condition the antipode is
pullback by inversion, as computed by `antipode_apply`. -/
theorem admitsAntipode_iff [Finite M] :
    AdmitsAntipode k (M → k) ↔ ∀ x : M, IsUnit x := by
  constructor
  · intro h x
    let := h.hopfAlgebra
    let e := pointEquiv k M
    simpa only [e.symm_apply_apply] using (Group.isUnit (e x)).map e.symm
  · intro h
    let := groupOfIsUnit h
    exact admitsAntipode k (M → k)

/-- EGNO 5.3.13. The monoid algebra admits an antipode exactly for groups,
even if the monoid is infinite. -/
theorem monoidAlgebra_admitsAntipode_iff :
    AdmitsAntipode k (MonoidAlgebra k M) ↔ ∀ x : M, IsUnit x := by
  constructor
  · intro h x
    let := h.hopfAlgebra
    let j := MonoidAlgebra.of k M
    have hx : IsGroupLikeElem k (j x) := MonoidAlgebra.isGroupLikeElem_of ..
    obtain ⟨y, hy⟩ := MonoidAlgebra.isGroupLikeElem_iff_mem_range_of.mp hx.antipode
    have xy : x * y = 1 := by
      apply MonoidAlgebra.of_injective (R := k)
      rw [map_mul, hy, map_one]
      exact hx.mul_antipode_cancel
    have yx : y * x = 1 := by
      apply MonoidAlgebra.of_injective (R := k)
      rw [map_mul, hy, map_one]
      exact hx.antipode_mul_cancel
    exact ⟨⟨x, y, xy, yx⟩, rfl⟩
  · intro h
    let := groupOfIsUnit h
    exact admitsAntipode k (MonoidAlgebra k M)

/-- In the group case the antipode on the monoid basis sends x to x⁻¹. -/
theorem monoidAlgebra_antipode_of {G : Type*} [Group G] (x : G) :
    antipode k (MonoidAlgebra.of k G x) = MonoidAlgebra.of k G x⁻¹ := by
  change antipode k (MonoidAlgebra.single x (1 : k)) =
    MonoidAlgebra.single x⁻¹ (1 : k)
  rw [MonoidAlgebra.antipode_single, antipode_one]

theorem functions_antipode_involutive {G : Type*} [Group G] [Finite G] :
    Function.Involutive (antipode k (A := G → k)) := by
  intro f
  funext x
  rw [antipode_apply, antipode_apply, inv_inv]

theorem monoidAlgebra_antipode_involutive {G : Type*} [Group G] :
    Function.Involutive (antipode k (A := MonoidAlgebra k G)) := by
  intro f
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single x c =>
    rw [MonoidAlgebra.antipode_single, MonoidAlgebra.antipode_single, inv_inv]
    rfl

end FiniteFunctions
end CatLib
