/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:36:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SpectralNormalization
public import CatLib.FusionCategory.Frobenius.RegularWeights
public import CatLib.FusionCategory.Frobenius.TraceSplitting

/-! # Balanced weights on two copies of a semisimple image algebra -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Spectrum

variable {V W E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup E] [Module ℂ E] {S : End ℂ V} {T : End ℂ W} {R : End ℂ E}
    {a b : ℂ} {x : V} {y : W}

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ E]

/-- Nondegenerate duality turns a pair of lower bounds into equalities. -/
theorem dual_pure (B : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (sep : ∀ x, (∀ y, B x y = 0) → x = 0)
    (inv : ∀ x y, B (S x) (T y) = B x y) (l : LowerBound S) (r : LowerBound T) :
    radial S = 1 := by
  apply pure.mpr
  intro a h
  have m := l a (root.mp h)
  have n : a ≠ 0 := by rintro rfl; norm_num at m
  have b : T.HasEigenvalue a⁻¹ := by
    rw [End.hasEigenvalue_iff,End.eigenspace_def,Ne,LinearMap.ker_eq_bot,
      LinearMap.injective_iff_surjective]
    intro s
    obtain ⟨x,e,k⟩ := h.exists_hasEigenvector
    apply k
    apply sep
    intro y
    obtain ⟨t,rfl⟩ := s y
    have c := inv x t
    rw [End.mem_eigenspace_iff.mp e,map_smul,LinearMap.smul_apply] at c
    rw [LinearMap.sub_apply,LinearMap.smul_apply,End.one_apply,map_sub,map_smul,← c,
      inv_smul_smul₀ n,sub_self]
  have p := r _ (root.mp b)
  rw [norm_inv,one_le_inv₀ (norm_pos_iff.mpr n)] at p
  exact le_antisymm p m

open Regular FusionMultiplicity.Rules.Slots

variable {G : Type} [Group G] {ρ : Representation ℂ G V}
    {L : (End ℂ V)ˣ} {u : End ℂ (imageAlgebra ρ)}

def pairing (ρ : Representation ℂ G V) : imageAlgebra ρ →ₗ[ℂ] imageAlgebra ρ →ₗ[ℂ] ℂ :=
  ((LinearMap.mul ℂ (imageAlgebra ρ)).flip).compr₂
    ((LinearMap.trace ℂ V).comp (imageAlgebra ρ).val.toLinearMap)

theorem separation (h : ρ.IsSemisimpleRepresentation) (X : imageAlgebra ρ)
    (e : ∀ Y, pairing ρ X Y = 0) : X = 0 := by
  apply Subtype.ext
  apply (semisimple_iff_trace_separates ρ).mp h X.val
  · rw [← Regular.span]; exact X.property
  intro Y hy
  rw [← Regular.span] at hy
  exact e ⟨Y,hy⟩

theorem balanced (h : ρ.IsSemisimpleRepresentation)
    (e : ∀ X, (u X).val = changeBasis L L X.val) {f : G}
    (l : LowerBound (lhs ρ f * u)) (r : LowerBound (rhs ρ f * u)) :
    radial (lhs ρ f * u) = 1 := by
  refine dual_pure (pairing ρ) (separation h) ?_ l r
  intro X Y
  change LinearMap.trace ℂ V ((rhs ρ f (u Y)).val * (lhs ρ f (u X)).val) =
    LinearMap.trace ℂ V (Y.val * X.val)
  rw [right_apply,left_apply,mul_assoc,← mul_assoc (ρ f⁻¹),← map_mul,inv_mul_cancel,
    map_one,one_mul,e,e,changeBasis_comp]
  simp only [changeBasis]
  rw [LinearMap.trace_mul_cycle, L.inv_val,one_mul]

/-- Evaluation transfers purity of the comparison operator to equality
of the two weight operators, even if the systems have mixed weights. -/
theorem equal_of_balanced (h : ρ.IsSemisimpleRepresentation)
    (e : ∀ X, (u X).val = changeBasis L L X.val) {f : G}
    (l : LowerBound (lhs ρ f * u)) (r : LowerBound (rhs ρ f * u)) :
    radial (ρ f * L.val) = radial L.val := by
  have k (X : imageAlgebra ρ) (v : V) :
      (ρ f * L.val) (X.val v) = ((lhs ρ f * u) X).val (L.val v) := by
    rw [End.mul_apply (lhs ρ f),left_apply,e]
    simp only [changeBasis,← End.mul_apply, mul_assoc,L.inv_val,mul_one]
  apply LinearMap.ext
  intro v
  have a := multiply (imageAlgebra ρ).val.toLinearMap (S := lhs ρ f * u) (T := L.val)
    (R := ρ f * L.val) k 1 v
  rw [balanced h e l r,End.one_apply] at a
  exact a

end Spectrum

end CatLib.Frobenius.Growth
