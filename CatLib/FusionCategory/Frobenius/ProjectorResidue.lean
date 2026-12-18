/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:44:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PrimeSupport

/-! # Projecting a relation to the actors in a fusion subcategory

On a subcategory orbit, every row of the categorical projector is
proportional to the original dimension vector. Cross multiplication
preserves this information over finite quotient rings, even if the
factor of proportionality is not integral.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "N" => fusionMultiplicity ℂ
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory

namespace PrimeOrbit

/-- Multiplicities in the projection of a virtual object times i* to S. -/
def projectRow (S : ClosedSimpleClasses ℂ C) (i : I) (r : I → ℤ) : I → ℤ :=
  fun a => if S.mem a then ∑ j, r j * (N a.rep i.rep j.rep : ℤ) else 0

def ProjectedResidue {L : Type} [Field L] (V : Set I) (χ : I → L) : Prop :=
  ∀ (S : ClosedSimpleClasses ℂ C) (i : I), (∃ k ∈ orbit (B) S.mem i, k ∈ V) →
    ∀ r, Relation V r → (∀ j ∈ V, r j ≠ 0 → j ∈ orbit (B) S.mem i) →
      value χ (projectRow S i r) = 0

theorem project_value {A : Type} [CommRing A] (w : I → A)
    (S : ClosedSimpleClasses ℂ C) (i : I) (r : I → ℤ) :
    value w (projectRow S i r) =
      ∑ j, (r j : A) * ∑ a ∈ univ.filter S.mem, (N a.rep i.rep j.rep : A) * w a := by
  simp only [value,LinearMap.coe_mk,AddHom.coe_mk,projectRow,apply_ite Int.cast,Int.cast_zero,
    ite_mul,zero_mul,← sum_filter,Int.cast_sum,Int.cast_mul,Int.cast_natCast,sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [mul_sum]

end PrimeOrbit
open PrimeOrbit
namespace Residue
variable (p : PivotalStructure C)
variable {D : Type} [CommRing D] {A : Type} [CommRing A]
variable (u : SimpleClass C → D) (b : D →+* ℂ) (inj : Function.Injective b)
variable (lifted : ∀ i, b (u i) = pivotalDimension ℂ p i.rep) (v : D →+* A)

include p b inj lifted

theorem project_pair (S : ClosedSimpleClasses ℂ C) (i j k : I)
    (hk : k ∈ orbit (B) S.mem i) (hj : j ∈ orbit (B) S.mem i) :
    (∑ a ∈ univ.filter S.mem, (N a.rep i.rep j.rep : A) * v (u a)) * v (u k) =
    (∑ a ∈ univ.filter S.mem, (N a.rep i.rep k.rep : A) * v (u a)) * v (u j) := by
  let e (y : I) := ∑ a ∈ univ.filter S.mem, (N a.rep i.rep y.rep : D) * u a
  have val (y : I) : b (e y) = OrbitProjector.entry p S i y := by
    simp only [e,map_sum,map_mul,map_natCast,lifted,OrbitProjector.entry]
  have cross : e j * u k = e k * u j := by
    obtain ⟨c,h⟩ := OrbitProjector.proportional p S i
    apply inj
    rw [map_mul,map_mul,val,val,lifted,lifted,h j hj,h k hk,mul_right_comm]
  simpa only [e,map_mul,map_sum,map_natCast] using congrArg v cross

theorem project_kills [Finite A] (hw : FiniteCharacter (fun a => v (u a))) (S : ClosedSimpleClasses ℂ C) (i k : I)
    (hk : k ∈ orbit (B) S.mem i) (r : I → ℤ) (hr : Relation {j | v (u j) ≠ 0} r)
    (support : ∀ j, v (u j) ≠ 0 → r j ≠ 0 → j ∈ orbit (B) S.mem i) :
    value (fun a => v (u a)) (projectRow S i r) * v (u k) = 0 := by
  let e (y : I) := ∑ a ∈ univ.filter S.mem, (N a.rep i.rep y.rep : A) * v (u a)
  have terms (j : I) : (r j : A) * e j * v (u k) = (r j : A) * v (u j) * e k := by
    by_cases h : j ∈ orbit (B) S.mem i
    · rw [mul_assoc,show e j * v (u k) = e k * v (u j) from project_pair p u b inj lifted v S i j k hk h,mul_assoc,mul_comm (e k)]
    by_cases z : r j = 0
    · simp [z]
    have zero : v (u j) = 0 := Classical.byContradiction fun nz => h (support j nz z)
    have gone : e j = 0 := by
      apply sum_eq_zero
      intro a ha
      have absent : N a.rep i.rep j.rep = 0 := by
        by_contra nz
        exact h ⟨a,(mem_filter.mp ha).2,(Perron.occurs ..).mpr (Nat.cast_ne_zero.mpr nz)⟩
      rw [absent,Nat.cast_zero,zero_mul]
    simp [gone,zero]
  rw [project_value,sum_mul]
  refine (sum_congr rfl fun j _ => terms j).trans ?_
  rw [← sum_mul]
  change value (fun a => v (u a)) r * e k = 0
  rw [vanish hw hr,zero_mul]

theorem projected_residue [Finite A] (hw : FiniteCharacter (fun a => v (u a)))
    {L : Type} [Field L] (q : A →+* L)
    (eq : ∀ a b, q a = q b ↔ a * (∑ i, v (u i) ^ 2) = b * (∑ i, v (u i) ^ 2)) :
    ProjectedResidue {j | v (u j) ≠ 0} (fun j => q (v (u j))) := by
  rintro S i ⟨k,hk,nz⟩ r hr supp
  have killed := project_kills p u b inj lifted v hw S i k hk r hr supp
  obtain ⟨c,hb⟩ := hw.socle (v (u k)) nz
  have z : q (value (fun a => v (u a)) (projectRow S i r)) = 0 := by
    rw [← map_zero q,eq,zero_mul,hb,← mul_assoc,killed,zero_mul]
  simpa only [value,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_mul,map_intCast] using z

end Residue
end CatLib.Frobenius.Tower
