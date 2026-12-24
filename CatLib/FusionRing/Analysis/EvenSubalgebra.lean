/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 23:37:04 +08:00
-/
module

public import CatLib.FusionRing.Analysis.IntegralInclusion
public import CatLib.FusionRing.Analysis.FiniteGroup
public import Mathlib.Data.ZMod.Basic

/-! # A proper fusion subalgebra with full support

For commutative convolution, the functions invariant under inversion
form a fusion subalgebra. Whenever the involution moves a point, the
correspondence in Proposition 6.4 and Theorem 6.5 fails even at standard weights.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open FunctionBlocks Finset
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    {P : FusionBialgebra I A} {S : Submodule ℂ (I → ℂ)}

theorem biprojection_support_injective :
    Function.Injective (fun b : {b // P.Biprojection b} => Function.support b.val) := by
  intro b c h
  apply Subtype.ext
  rw [← supportProj_eq b.property.projection,← supportProj_eq c.property.projection]
  exact congrArg indicator h

theorem fromBiprojection_injective :
    Function.Injective (fromBiprojection (P := P)) := by
  intro b c e
  have h := congrArg (fun T : P.FusionSubalgebras => active T.val) e
  change active (coordinateIdeal (Function.support b.val)) =
    active (coordinateIdeal (Function.support c.val)) at h
  rw [active_coordinateIdeal,active_coordinateIdeal] at h
  exact biprojection_support_injective h

theorem fromBiprojection_iff (T : P.FusionSubalgebras) :
    T ∈ Set.range fromBiprojection ↔
      T.property.IntegralInclusion ∧ T.property.restrict.weights.Multiplicative := by
  rw [← T.property.range_iff]
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨_,b.property,rfl⟩
  rintro ⟨b,hb,e⟩
  exact ⟨⟨_,hb⟩,Subtype.ext e.symm⟩

/-- The unrestricted bijection of Theorem 6.5 is possible exactly
when every inclusion is integral and every restricted pair has the
intrinsic weights. The condition also tests arbitrary set bijections. -/
theorem subalgebraEquiv_iff :
    Nonempty (P.FusionSubalgebras ≃ {b // P.Biprojection b}) ↔
      ∀ T : P.FusionSubalgebras,
        T.property.IntegralInclusion ∧ T.property.restrict.weights.Multiplicative := by
  constructor
  · rintro ⟨e⟩ T
    let := Finite.of_injective _ (biprojection_support_injective (P := P))
    have a : Function.Surjective (e ∘ fromBiprojection) :=
      Finite.injective_iff_surjective.mp (e.injective.comp fromBiprojection_injective)
    obtain ⟨b,h⟩ := a (e T)
    exact (fromBiprojection_iff T).mp ⟨b,e.injective h⟩
  intro h
  exact ⟨(Equiv.ofBijective fromBiprojection
    ⟨fromBiprojection_injective,fun T => (fromBiprojection_iff T).mpr (h T)⟩).symm⟩

theorem subalgebraEquiv_intrinsic (m : P.weights.Multiplicative) :
    Nonempty (P.FusionSubalgebras ≃ {b // P.Biprojection b}) ↔
      ∀ T : P.FusionSubalgebras, T.property.IntegralInclusion := by
  rw [subalgebraEquiv_iff]
  exact ⟨fun h T => (h T).1,fun h T => ⟨h T,T.property.weights_multiplicative m⟩⟩

/-- Testing the whole algebra already forces the intrinsic weights.
It remains to test the inclusions on the normalized atoms. -/
theorem subalgebraEquiv_criterion :
    Nonempty (P.FusionSubalgebras ≃ {b // P.Biprojection b}) ↔
      P.weights.Multiplicative ∧ ∀ T : P.FusionSubalgebras, T.property.IntegralInclusion := by
  refine ⟨fun a => ⟨?_,fun T => (subalgebraEquiv_iff.mp a T).1⟩,fun ⟨m,h⟩ =>
    (subalgebraEquiv_intrinsic m).mpr h⟩
  have h : P.IsFusionSubalgebra ⊤ :=
    ⟨fun _ _ _ _ => trivial,trivial,fun _ _ _ _ => trivial,fun _ _ => trivial⟩
  have t := h.hull_iff.mpr (subalgebraEquiv_iff.mp a ⟨_,h⟩).2
  have u : indicator (active (⊤ : Submodule ℂ (I → ℂ))) = 1 :=
    funext fun _ => indicator_eq_one.mpr (mem_active.mpr ⟨1,trivial,one_ne_zero⟩)
  rw [u] at t
  exact P.multiplicative_iff_square.mpr ⟨_,by
    rw [← P.fourier_convolution,t.convolution,map_smul]⟩

variable (P)

def evenFunctions : Submodule ℂ (I → ℂ) where
  carrier := {x | ∀ i, x (P.dual i) = x i}
  zero_mem' _ := rfl
  add_mem' a b i := congrArg₂ (· + ·) (a i) (b i)
  smul_mem' c _ a i := congrArg (c • ·) (a i)

theorem mem_even {x : I → ℂ} : x ∈ P.evenFunctions ↔ P.adjoint x = star x := by
  change (∀ i, x (P.dual i) = x i) ↔ _
  rw [funext_iff]
  simp only [P.adjoint_apply,Pi.star_apply,star_injective.eq_iff]

theorem even_subalgebra (c : ∀ x y : A, x*y = y*x) :
    P.IsFusionSubalgebra P.evenFunctions where
  mul := fun _ _ a b i => congrArg₂ (· * ·) (a i) (b i)
  unit := by rw [mem_even,adjoint_point,dual_unit,point_star]
  product := by
    intro x y a b
    rw [P.mem_even,P.adjoint_convolution,(P.mem_even.mp a),(P.mem_even.mp b),
      P.star_convolution,convolution,convolution,c]
  adjoint := by
    intro x a
    rw [P.mem_even,P.adjoint_adjoint,(P.mem_even.mp a),star_star]

theorem even_not_ideal {i : I} (n : P.dual i ≠ i) :
    P.evenFunctions ≠ coordinateIdeal (active P.evenFunctions) := by
  intro e
  have a : i ∈ active P.evenFunctions :=
    mem_active.mpr ⟨1,fun _ => rfl,one_ne_zero⟩
  have k := coordinate_iff_points.mp e _ a
  have d : point i (P.dual i) = point i i := k i
  rw [point_self,point_apply,ite_eq_right n] at d
  exact zero_ne_one d

theorem no_subalgebra_bijection (c : ∀ x y : A, x*y = y*x)
    {i : I} (n : P.dual i ≠ i) :
    ¬ Nonempty (P.FusionSubalgebras ≃ {b // P.Biprojection b}) := by
  intro e
  have h := P.even_subalgebra c
  exact P.even_not_ideal n (h.integral_iff.mp (subalgebraEquiv_iff.mp e ⟨_,h⟩).1)

namespace FiniteGroup
variable {G : Type*} [CommGroup G] [Fintype G]

theorem carrier_commutes (x y : Carrier G) : x*y = y*x := by
  let b := basis G
  have t (i j) : b i * b j = b j * b i := by
    rw [product,product,mul_comm]
  rw [← b.sum_repr x,sum_mul,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc,mul_smul_comm,← b.sum_repr y,mul_sum,sum_mul]
  simp only [mul_smul_comm,smul_mul_assoc,t i]

/-- The cyclic group of order three has an additional fusion
subalgebra, even with the intrinsic weights and dual Young. -/
theorem cyclic_three :
    let Q := standard (Multiplicative (ZMod 3))
    Q.weights.Multiplicative ∧ Q.DualYoung ∧ Q.IsFusionSubalgebra Q.evenFunctions ∧
    (¬ ∃ b, Q.Biprojection b ∧ Q.evenFunctions = coordinateIdeal (Function.support b)) ∧
    ¬ Nonempty (Q.FusionSubalgebras ≃ {b // Q.Biprojection b}) := by
  let Q := standard (Multiplicative (ZMod 3))
  have n : Q.dual (Multiplicative.ofAdd 1) ≠ Multiplicative.ofAdd 1 :=
    show (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ ≠ Multiplicative.ofAdd 1 by decide
  have h := Q.even_subalgebra carrier_commutes
  exact ⟨multiplicative _,dualYoung,h,fun e => Q.even_not_ideal n (h.recovered_iff.mp e).1,
    Q.no_subalgebra_bijection carrier_commutes n⟩

end FiniteGroup

end CatLib.FusionBialgebra
