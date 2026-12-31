/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:32:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AxisPoles

/-! # Evaluating on a subring of a function field -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Axis

open Arrangement

variable {J k K E : Type} [Field k] [Field K] [Algebra k K] [Field E]
    {p : ℕ} {z : J → K} {a : (J → Fin p) → K} {U : Finset J}
    {S : Finset (J → Fin p)} {D : Subring K} {L : IntermediateField k K}

/-- A homomorphism defined only on the chosen ring of definition. -/
structure PartialMap (K E : Type) [Field K] [Field E] where
  dom : Subring K
  hom : dom →+* E

namespace PartialMap

variable (f : PartialMap K E) {x y : K}

def val (x : K) : E := if h : x ∈ f.dom then f.hom ⟨x,h⟩ else 0

theorem on_mem (h : x ∈ f.dom) : f.val x = f.hom ⟨x,h⟩ := dite_eq_left h

@[simp] theorem zero : f.val 0 = 0 := (f.on_mem f.dom.zero_mem).trans (map_zero _)
@[simp] theorem one : f.val 1 = 1 := (f.on_mem f.dom.one_mem).trans (map_one _)

theorem add (a : x ∈ f.dom) (b : y ∈ f.dom) : f.val (x+y) = f.val x + f.val y := by
  rw [f.on_mem (f.dom.add_mem a b),f.on_mem a,f.on_mem b]
  exact map_add f.hom ⟨x,a⟩ ⟨y,b⟩

theorem mul (a : x ∈ f.dom) (b : y ∈ f.dom) : f.val (x*y) = f.val x * f.val y := by
  rw [f.on_mem (f.dom.mul_mem a b),f.on_mem a,f.on_mem b]
  exact map_mul f.hom ⟨x,a⟩ ⟨y,b⟩

theorem pow (a : x ∈ f.dom) (m : ℕ) : f.val (x^m) = f.val x ^ m := by
  rw [f.on_mem (f.dom.pow_mem a m),f.on_mem a]
  exact map_pow f.hom ⟨x,a⟩ m

theorem inv (a : x ∈ f.dom) (b : x⁻¹ ∈ f.dom) : f.val x⁻¹ = (f.val x)⁻¹ := by
  by_cases e : x = 0
  · rw [e,inv_zero,f.zero,inv_zero]
  exact eq_inv_of_mul_eq_one_left (by rw [← f.mul b a,inv_mul_cancel₀ e,f.one])

def restrict (le : D ≤ f.dom) : D →+* E := f.hom.comp (Subring.inclusion le)

theorem restrict_apply (le : D ≤ f.dom) (x : D) :
    f.restrict le x = f.val x.val := (f.on_mem (le x.2)).symm

theorem integral {V : ValuationSubring E} (le : D ≤ f.dom) (regular : ∀ d ∈ D, f.val d ∈ V)
    (m : x ∈ f.dom) (int : IsIntegral D x) : f.val x ∈ V := by
  let _ := (Subring.inclusion le).toAlgebra
  have : IsScalarTower D f.dom K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have t : IsIntegral D (⟨x,m⟩ : f.dom) :=
    IsIntegral.tower_bot (show Injective (algebraMap f.dom K) from Subtype.val_injective) int
  let e : D →+* V := (f.restrict le).codRestrict V.toSubring fun u =>
    (f.restrict_apply le u).symm ▸ regular u u.2
  have a := IsIntegral.map_of_comp_eq e f.hom rfl t
  obtain ⟨v,hv⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral a
  rw [f.on_mem m,← hv]
  exact v.2

theorem applied {R : Type} [CommRing R] {i : R →+* K} (m : ∀ x, i x ∈ f.dom) :
    ∃ h : R →+* E, ∀ x, h x = f.val (i x) :=
  ⟨f.hom.comp (i.codRestrict f.dom m),fun x => (f.on_mem (m x)).symm⟩

theorem on_part (mz : ∀ j, z j ∈ f.dom) (ma : ∀ i, a i ∈ f.dom) :
    part z a S U ∈ f.dom ∧ f.val (part z a S U) = part (f.val ∘ z) (f.val ∘ a) S U := by
  let v (j) : f.dom := ⟨z j,mz j⟩
  let b (i) : f.dom := ⟨a i,ma i⟩
  let w := ∑ i ∈ S, (∏ j ∈ U, v j ^ (i j).val) * (b i)^p
  have e : f.dom.subtype w = part z a S U := by
    simp only [w,map_sum,map_prod,map_mul,map_pow]
    rfl
  rw [← e]
  refine ⟨w.2,?_⟩
  rw [Subring.subtype_apply,f.on_mem w.2]
  change f.hom w = _
  simp only [w,map_sum,map_mul,map_prod,map_pow,part,comp_apply]
  simp_rw [fun j => f.on_mem (mz j),fun i => f.on_mem (ma i)]
  rfl

end PartialMap

end Axis

end CatLib.Frobenius.External.Companion.Specialization
