/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 13:25:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FunctionPermutations

/-! # Connected integral functions on a regular cover -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Diagonal

open MvPolynomial Submodule

variable {n : ℕ} {k K R S : Type} [Field k] [Field K] [Algebra k K]
    [CommRing R] [CommRing S] {x : Fin n → K}

open Topology
variable {Z U : Type} [TopologicalSpace Z] [Group U] [MulAction U Z] (q : C(Z,Space n))

/-- Properties of the integral functions supplied by Riemann existence. -/
structure PointModel (q : C(Z,Space n)) : Prop where
  finite : let _ := functionConstants q
           Algebra.FiniteType ℂ (functions q)
  points : let _ := functionConstants q
           Bijective (atPoint q)
  descend : ∀ x ∈ functions q, (∀ y z, q y = q z → x y = x z) → x ∈ baseFunctions q

variable {q} (L : PointModel q)

theorem functions_trivial [ConnectedSpace Z] (x : functions q) (e : x*x = x) :
    x = 0 ∨ x = 1 := by
  have v (z : Z) : x.val z ∈ ({0,1} : Set ℂ) := by
    rw [mem_insert_iff,mem_singleton_iff,← IsIdempotentElem.iff_eq_zero_or_one]
    exact congrArg (fun b : functions q => b.val z) e
  let S := ({0,1} : Set ℂ)
  have : Finite S := (finite_singleton _).insert _
  have : DiscreteTopology S := inferInstance
  have h := (IsLocallyConstant.iff_continuous _).mpr (x.val.continuous.subtype_mk v)
  obtain ⟨z⟩ := (inferInstance : Nonempty Z)
  have a (y) : x.val y = x.val z := congrArg Subtype.val (h.apply_eq_of_preconnectedSpace y z)
  rcases v z with b|b
  · exact .inl (Subtype.ext (ContinuousMap.ext fun t => (a t).trans b))
  exact .inr (Subtype.ext (ContinuousMap.ext fun t => (a t).trans b))

include L in

theorem PointModel.specialize {K : Type} [Field K] (φ : functions q →+* K) :
    ∃ z : Z, ∀ a ∈ RingHom.ker φ, (a : functions q).val z = 0 := by
  let _ := functionConstants q
  have := L.finite
  obtain ⟨I,_,m⟩ := Ideal.exists_le_maximal _ (RingHom.ker_ne_top φ)
  let _ := Ideal.Quotient.field I
  have := finite_of_finite_type_of_isJacobsonRing ℂ (functions q ⧸ I)
  let f : (functions q ⧸ I) →ₐ[ℂ] ℂ := IsAlgClosed.lift
  obtain ⟨z,e⟩ := L.points.2 (f.comp (Ideal.Quotient.mkₐ ℂ I))
  refine ⟨z,fun a h => ?_⟩
  change atPoint q z a = 0
  rw [e,AlgHom.comp_apply,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem.mpr (m h),map_zero]

variable (C : IsQuotientCoveringMap q U)

include C in
def regularAction : U →* RingAut C(Z,ℂ) :=
  let _ := C.toContinuousConstSMul
  translate _ _

theorem regular_stable : Stable (regularAction C) (functions q) := by
  let _ := C.toContinuousConstSMul
  apply stable_closure
  exact fun g x h => (show regularAction C g x = x from fixed_base q g (fun _ => C.map_smul g)
    ⟨_,h⟩).symm ▸ h

include L in
theorem PointModel.free :
    FreeAction.Free (regular_stable C).action.range (functions q) := by
  let _ := functionConstants q
  rintro K _ φ ⟨_,g,rfl⟩ fix
  obtain ⟨z,h⟩ := L.specialize φ
  have e : g⁻¹ • z = z := by
    apply L.points.1
    ext a
    exact sub_eq_zero.mp (h ((regular_stable C).action g a - a)
      (by rw [RingHom.mem_ker,map_sub,sub_eq_zero]; exact fix a))
  have t : g⁻¹ = 1 := C.isCancelSMul.right_cancel _ _ z (e.trans (one_smul _ _).symm)
  exact Subtype.ext ((congrArg (regular_stable C).action (inv_eq_one.mp t)).trans (map_one _))

include L

theorem PointModel.invariants :
    functions q ⊓ Specialization.invariants (regularAction C) = baseFunctions q := by
  let _ := C.toContinuousConstSMul
  apply le_antisymm
  · intro x m
    refine L.descend x m.1 fun y z e => ?_
    obtain ⟨g,b⟩ := C.apply_eq_iff_mem_orbit.mp e
    have eq := congrArg (fun a : C(Z,ℂ) => a z) (m.2 g⁻¹)
    change x (g⁻¹⁻¹ • z) = x z at eq
    rwa [inv_inv,show g • z = y from b] at eq
  exact fun x h => ⟨sub_functions q h,fun g => fixed_base q g (fun _ => C.map_smul g) ⟨_,h⟩⟩

include C in
theorem PointModel.domain [ConnectedSpace Z] [Finite U] (positive : 0 < n) :
    IsDomain (functions q) := by
  let _ := extendsBase q
  have g := (regular_stable C).galois (sub_functions q) (L.invariants C)
  have : Finite (regular_stable C).action.range :=
    Finite.of_surjective _ (regular_stable C).action.rangeRestrict_surjective
  let _ := Fintype.ofFinite (regular_stable C).action.range
  have : FaithfulSMul (baseFunctions q) (functions q) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (Subring.inclusion_injective (sub_functions q))
  obtain ⟨_,_⟩ := base_normal q positive C.surjective
  have : IsReduced (functions q) := by
    constructor
    rintro x ⟨n,e⟩
    exact Subtype.ext (ContinuousMap.ext fun z => (IsReduced.eq_zero (x.val z)
      ⟨n,by rw [← show evaluate z x.val = x.val z from rfl,← map_pow,
        ← Subring.coe_pow, e,Subring.coe_zero,map_zero]⟩))
  exact FreeAction.domain (A := baseFunctions q) (L.free C) functions_trivial

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
