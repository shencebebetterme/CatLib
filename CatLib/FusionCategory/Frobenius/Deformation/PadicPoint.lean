/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:22:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.FiniteAdicModules
public import CatLib.FusionCategory.Frobenius.PadicCoefficients

/-! # Integral points of a mixed-characteristic curve
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {ℓ : ℕ} [Fact ℓ.Prime]

variable {B : Type*} [CommRing B] [IsDomain B] [Algebra ℤ_[ℓ] B]

theorem torsion_free (ne : (ℓ : B) ≠ 0) : Module.IsTorsionFree ℤ_[ℓ] B := by
  rw [Module.isTorsionFree_iff_algebraMap_injective,injective_iff_map_eq_zero]
  intro z hz
  by_contra h
  have v := congrArg (algebraMap ℤ_[ℓ] B) (PadicInt.unitCoeff_spec h)
  rw [hz,map_mul,map_pow,map_natCast] at v
  exact mul_ne_zero (((PadicInt.unitCoeff h).isUnit.map _).ne_zero) (pow_ne_zero _ ne) v.symm

omit [IsDomain B] in
theorem bound [Module.Finite ℤ_[ℓ] B] (f : B →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ) (b : B) :
    ‖f b‖ ≤ 1 := by
  obtain ⟨n,s,g⟩ := Module.Finite.exists_fin (R := ℤ_[ℓ]) (M := B)
  by_contra! h
  obtain ⟨r,v⟩ := pow_unbounded_of_one_lt (∑ i, ‖f (s i)‖) h
  obtain ⟨c,e⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ_[ℓ] (v := s)
    (x := b ^ r)).mp (by rw [g]; exact Submodule.mem_top)
  apply v.not_ge
  rw [← norm_pow,← map_pow,← e,map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Algebra.smul_def,map_mul,f.commutes,norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  exact (PadicAlgCl.norm_extends ℓ (c i)).trans_le (PadicInt.norm_le_one _)

open IsLocalRing

theorem Curve.embedding [IsLocalRing B] [IsNoetherianRing B] [Finite (ResidueField B)]
    (h : Curve B) (e : (ℓ : B) ∈ maximalIdeal B) (ne : (ℓ : B) ≠ 0) :
    ∃ f : B →+* PadicAlgCl ℓ, Injective f ∧ ∀ b, ‖f b‖ ≤ 1 := by
  have := h.finite e ne
  have := torsion_free ne
  have := torsion_free (ℓ := ℓ) (B := PadicAlgCl ℓ) (Nat.cast_ne_zero.mpr
    (Fact.out : ℓ.Prime).ne_zero)
  let f := IsAlgClosed.lift (R := ℤ_[ℓ]) (S := B) (M := PadicAlgCl ℓ)
  refine ⟨f.toRingHom,(injective_iff_map_eq_zero _).mpr ?_,bound f⟩
  intro a ha
  by_contra z
  obtain ⟨n,v⟩ := h a z
  obtain ⟨x,t⟩ := Ideal.mem_span_singleton.mp (v (Ideal.pow_mem_pow e n))
  apply_fun f.toRingHom at t
  rw [map_mul,ha,zero_mul,map_pow,map_natCast] at t
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero) t

end CatLib.Frobenius.Deformation
