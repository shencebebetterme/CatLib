/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 21:58:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CohomologyAction
public import CatLib.FusionCategory.Frobenius.AlternatingRoots
public import CatLib.FusionCategory.Frobenius.SimpleWeights
public import CatLib.LinearAlgebra.ConjugationTrace

/-! # The invariant term for an irreducible geometric restriction

The endomorphisms invariant under the geometric group form the scalar
line. Thus the invariant polynomial in a comparison for the adjoint
system is always X − 1, including when the coefficient place changes.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module Polynomial Representation

variable {A B V : Type} [Group A] [Group B]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ A V} {i : B →* A}

theorem adjoint_character (ρ : Representation ℂ A V) (a : A) :
    character (ρ.linHom ρ) a = character ρ a * character ρ a⁻¹ := by
  let g : V ≃ₗ[ℂ] V :=
    { ρ a with
      invFun := ρ a⁻¹
      left_inv := ρ.inv_self_apply a
      right_inv := ρ.self_inv_apply a }
  exact trace_conjugation g

omit [FiniteDimensional ℂ V] in
private theorem scalar_fixed (ρ : Representation ℂ A V) (a : A) (z : ℂ) :
    (ρ.linHom ρ) a (z • 1) = z • 1 := by
  change ρ a * ((z • 1) * ρ a⁻¹) = z • 1
  rw [smul_mul_assoc,one_mul,mul_smul_comm,← map_mul,mul_inv_cancel,map_one]

theorem scalar_invariants (h : (pull ρ i).IsIrreducible) :
    (pull (ρ.linHom ρ) i).invariants = ℂ ∙ (1 : End ℂ V) := by
  ext T
  rw [Submodule.mem_span_singleton]
  refine ⟨fun mem => ?_,fun ⟨z,e⟩ g => by rw [← e]; exact scalar_fixed ρ (i g) z⟩
  let u : IntertwiningMap (pull ρ i) (pull ρ i) :=
    { toLinearMap := T
      isIntertwining' := by
        intro g
        change T * ρ (i g) = ρ (i g) * T
        have e : ρ (i g) * (T * ρ (i g)⁻¹) = T := mem g
        conv_lhs =>
          rw [← e,mul_assoc,mul_assoc,← map_mul ρ,inv_mul_cancel,map_one,mul_one] }
  obtain ⟨z,hz⟩ := IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := pull ρ i) |>.surjective u
  exact ⟨z,LinearMap.ext fun x => congrArg
    (fun r : IntertwiningMap (pull ρ i) (pull ρ i) => r x) hz⟩

variable [TopologicalSpace A] [TopologicalSpace B] [CompactSpace B] [T2Space A]
  [IsTopologicalGroup A]

theorem NormalInclusion.adjoint_polynomial (N : NormalInclusion i)
    (h : (pull ρ i).IsIrreducible) (a : A) :
    ((N.coefficients (ρ.linHom ρ)).h0 a).charpoly = X - 1 := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ B) (pull ρ i).asModule
  have e : (N.coefficients (ρ.linHom ρ)).h0 a = 1 := by
    apply LinearMap.ext
    rintro ⟨T,m⟩
    apply Subtype.ext
    change (ρ.linHom ρ) a T = T
    rw [scalar_invariants h,Submodule.mem_span_singleton] at m
    obtain ⟨z,hz⟩ := m
    rw [← hz,scalar_fixed]
  rw [e,LinearMap.charpoly_one,scalar_invariants h,finrank_span_singleton (one_ne_zero : (1 : End ℂ V) ≠ 0),pow_one]

omit [TopologicalSpace A] [CompactSpace B] [T2Space A] [IsTopologicalGroup A]
  [FiniteDimensional ℂ V] in
theorem rigidOn_iff_dimension {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    [FiniteDimensional ℂ (adicH1 κ.toRingHom (pull (ρ.linHom ρ) i))] :
    RigidOn i κ ρ ↔ finrank ℂ (adicH1 κ.toRingHom (pull (ρ.linHom ρ) i)) = 0 := by
  rw [RigidOn,pull_linHom,continuousRigid_iff,Submodule.finrank_eq_zero]

omit [CompactSpace B] in
theorem ArithmeticAction.inclusion {φ : B ≃ₜ* B} (D : ArithmeticAction φ) :
    NormalInclusion D.embed := by
  refine ⟨D.continuous_embed,Function.LeftInverse.injective (g := D.left) (fun _ => rfl),?_⟩
  rw [← D.ker_right]
  infer_instance

end CatLib.Frobenius.External.Companion
