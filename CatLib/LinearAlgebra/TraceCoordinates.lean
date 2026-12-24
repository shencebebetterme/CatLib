/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:16:15 +08:00
-/
module

public import CatLib.LinearAlgebra.PositiveTrace
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Jacobson.Semiprimary
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Function coordinates for finite commutative tracial algebras

Split the algebra by its maximal ideals. Each resulting coordinate
idempotent is self-adjoint by faithfulness, so these coordinates also
preserve the star.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsPositiveTrace
open Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t)
include ht

theorem normal_idempotent {e : A} (h : Commute e (star e)) (he : IsIdempotentElem e) :
    star e = e := by
  have z : (1-star e) * e = 0 := by
    apply ht.eq_zero_of_star_mul_self
    rw [star_mul,star_sub,star_one,star_star,mul_assoc,← mul_assoc (1-e),
      ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right h)).eq]
    rw [mul_assoc (1-star e),sub_mul (1 : A) e e,one_mul,he.eq,sub_self,mul_zero,mul_zero]
  rw [sub_mul,one_mul,sub_eq_zero] at z
  exact (congrArg star z).trans (by rw [star_mul,star_star,← z])

theorem pi_map_star {I : Type*} [Fintype I] (F : (I → ℂ) ≃ₐ[ℂ] A) (x : I → ℂ) :
    F (star x) = star (F x) := by
  have p (i : I) : star (F (Pi.single i 1)) = F (Pi.single i 1) := by
    apply ht.normal_idempotent
    · obtain ⟨y,e⟩ := F.surjective (star (F (Pi.single i 1)))
      rw [← e]
      exact (Commute.all _ y).map F
    change F _ * F _ = F _
    rw [← map_mul,← Pi.single_mul_left,Pi.single_eq_same,one_mul]
  have e : x = ∑ i, x i • (Pi.single i 1 : I → ℂ) := by
    conv_lhs => rw [← univ_sum_single x]
    refine sum_congr rfl fun i _ => ?_
    ext1 j
    simp [Pi.single_apply]
  rw [e]
  have q (i : I) : star (Pi.single i 1 : I → ℂ) = Pi.single i 1 := by
    ext1 j
    simp [Pi.single_apply]
  simp only [star_sum,star_smul,map_sum,map_smul,p,q]

theorem exists_starAlgEquiv_fun [FiniteDimensional ℂ A] (h : ∀ a b : A, a*b = b*a) :
    ∃ n : ℕ, Nonempty ((Fin n → ℂ) ≃⋆ₐ[ℂ] A) := by
  let : CommRing A := { (inferInstance : Ring A) with mul_comm := h }
  let : IsSemisimpleRing A := ht.isSemisimpleRing
  let : IsArtinianRing A := isArtinian_of_tower ℂ inferInstance
  let := Fintype.ofFinite (MaximalSpectrum A)
  let e (m : MaximalSpectrum A) : (A ⧸ m.asIdeal) ≃ₐ[ℂ] ℂ :=
    (AlgEquiv.ofBijective (Algebra.ofId ℂ _) IsAlgClosed.algebraMap_bijective_of_isIntegral).symm
  let E := ((IsArtinianRing.equivPi A).restrictScalars ℂ).trans (AlgEquiv.piCongrRight e)
  let F := (AlgEquiv.piCongrLeft ℂ (fun _ => ℂ) (Fintype.equivFin _).symm).trans E.symm
  exact ⟨_,⟨StarAlgEquiv.ofAlgEquiv F (ht.pi_map_star F)⟩⟩

end CatLib.IsPositiveTrace
