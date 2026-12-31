/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:49:01 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TameProbes

/-! # Simultaneous domains of definition for a finite family of algebraic functions -/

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

open MvPolynomial IntermediateField Filter

variable {b : MvPolynomial J k} {f : PartialMap K E} {G : Filter (PartialMap K E)}

open scoped nonZeroDivisors

def Full (D : Subring K) : Prop := ∀ x : K, IsIntegral D x → x ∈ D

variable [Finite J] [Algebra.IsAlgebraic (adjoin k (range z)) K]

theorem single_domain (ind : AlgebraicIndependent k z) (x : K) :
    ∃ d : MvPolynomial J k, d ≠ 0 ∧ ∀ S : Subring K, Full S →
      poly (algebraMap k K) z ≤ S → (aeval z d)⁻¹ ∈ S → x ∈ S := by
  let F := adjoin k (range z)
  let R := poly (algebraMap k K) z
  have h : Parameters (algebraMap k K) z R 1 :=
    ⟨ind,le_refl _,1,(map_one _).symm,le_refl _,R.one_mem,by simp,fun x m =>
      ⟨0,by simpa using m⟩⟩
  let _ := h.normal.embed.toAlgebra
  have := h.normal.fractionRing
  have : IsScalarTower R F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨a,ha⟩ := IsIntegral.exists_multiple_integral_of_isLocalization R⁰ x
    (Algebra.IsIntegral.isIntegral (R := F) x)
  obtain ⟨d,e⟩ := a.val.2
  have ne : a.val.val ≠ 0 := fun u => nonZeroDivisors.ne_zero a.2 (Subtype.ext u)
  refine ⟨d,fun z => ne (e.symm.trans (by rw [z,map_zero])),fun S sat sub inv => ?_⟩
  change aeval _ d = _ at e
  rw [e] at inv
  have eq : IsIntegral R (a.val.val * x) := ha
  have m := S.mul_mem inv (sat _ (integral_le sub eq))
  rwa [← mul_assoc,inv_mul_cancel₀ ne,one_mul] at m

theorem finite_domain (ind : AlgebraicIndependent k z) (H : Finset K) :
    ∃ d : MvPolynomial J k, d ≠ 0 ∧ ∀ S : Subring K, Full S →
      poly (algebraMap k K) z ≤ S → (aeval z d)⁻¹ ∈ S → ∀ x ∈ H, x ∈ S := by
  choose a n h using single_domain ind
  refine ⟨∏ x ∈ H, a x,Finset.prod_ne_zero_iff.mpr (fun _ _ => n _),
    fun S sat sub inv x m => h x S sat sub ?_⟩
  let c := ∏ y ∈ H.erase x, a y
  have nc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => n _
  have inj : Injective (aeval z (R := k)) := ind
  have nz := (map_ne_zero_iff _ inj).mpr nc
  rw [← Finset.mul_prod_erase _ a m] at inv
  change (aeval z (a x * c))⁻¹ ∈ S at inv
  have w := S.mul_mem (sub (show aeval z c ∈ poly (algebraMap k K) z from ⟨_,rfl⟩)) inv
  rwa [map_mul,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ nz,one_mul] at w

end Axis

end CatLib.Frobenius.External.Companion.Specialization
