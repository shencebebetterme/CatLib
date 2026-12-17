/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:36:28 +08:00
-/
module

public import CatLib.Modular.NormalizedTrace
public import CatLib.FusionCategory.Sphericalization.CanonicalFourthDual
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! # Integer fusion-channel traces (EGNO 8.19.4) -/

@[expose] public section
noncomputable section
namespace CatLib.BraidedFusionTrace
open CategoryTheory MonoidalCategory CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k]

/-- The trace of an involution is an integer scalar, including in
characteristic two, where diagonalizability need not hold. -/
theorem trace_int_of_involutive {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (T : Module.End k V) (sq : Function.Involutive T) : ∃ n : ℤ, (n : k) = LinearMap.trace k V T := by
  change LinearMap.trace k V T ∈ (Int.castRingHom k).range
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits T.charpoly)]
  apply Subring.multiset_sum_mem
  intro a ha
  have eig := (T.hasEigenvalue_iff_isRoot_charpoly a).mpr ((Polynomial.mem_roots T.charpoly_monic.ne_zero).mp ha)
  obtain ⟨v, hv⟩ := eig.exists_hasEigenvector
  have rel := hv.pow_apply 2
  change T (T v) = a ^ 2 • v at rel
  rw [sq] at rel
  have scalar : a ^ 2 = 1 := smul_left_injective k hv.2 (by simpa using rel.symm)
  obtain rfl | e := sq_eq_one_iff.mp scalar
  · exact Subring.one_mem _
  · rw [e]
    exact Subring.neg_mem _ (Subring.one_mem _)

variable {C : Type*} [Category* C] [FusionCategory k C]

/-- A single choice of the double-dual comparison gives integral
multiplicity-space traces simultaneously for all triples. -/
theorem exists_comparison_integer_fusionTrace :
    ∃ ψ : 𝟭 C ≅ doubleDual C, ∀ (Y Z W : C),
      ∃ n : ℤ, (n : k) = LinearMap.trace k _ (Linear.rightComp k W (tensorDefect k ψ Y Z).hom) := by
  obtain ⟨ψ, balanced⟩ := exists_balanced_comparison (C := C) k
  have mon := fourthSquare_tensorCompatible_of_balanced_simples k ψ balanced
  let lift (Y : C) : NormalizedLift Y ((SphericalCover.fourthSquare ψ).app Y) :=
    ⟨ψ.app Y, (SphericalCover.fourthSquare_hom ψ Y).symm⟩
  refine ⟨ψ, fun Y Z W => trace_int_of_involutive k _ ?_⟩
  let xy : SphericalCover (SphericalCover.fourthSquare ψ) :=
    ⟨Y ⊗ Z, NormalizedLift.tensor mon (lift Y) (lift Z)⟩
  have sq := SphericalCover.involution_sq ψ xy
  have factor : SphericalCover.involution ψ xy = (tensorDefect k ψ Y Z).hom := by
    change ((_ ⊗ₘ _) ≫ (doubleDualTensor Y Z).hom) ≫ _ = (_ ⊗ₘ _) ≫ _ ≫ _
    exact Category.assoc _ _ _
  rw [factor] at sq
  intro f
  change (f ≫ (tensorDefect k ψ Y Z).hom) ≫ (tensorDefect k ψ Y Z).hom = f
  rw [Category.assoc, sq, Category.comp_id]

omit [IsAlgClosed k] in
/-- For a tensor-compatible comparison the channel operator is the identity,
so its ordinary trace is the full fusion multiplicity. -/
theorem pivotal_fusionTrace (p : PivotalStructure C) (Y Z W : C) :
    LinearMap.trace k _ (Linear.rightComp k W (tensorDefect k p.iso Y Z).hom) =
      Module.finrank k (W ⟶ Y ⊗ Z) := by
  have d : (tensorDefect k p.iso Y Z).hom = 𝟙 (Y ⊗ Z) := by
    change ((p.iso.app Y).hom ⊗ₘ (p.iso.app Z).hom) ≫ (doubleDualTensor Y Z).hom ≫ _ = _
    rw [← Category.assoc]
    change ((p.iso.hom.app Y ⊗ₘ p.iso.hom.app Z) ≫ (doubleDualTensor Y Z).hom) ≫ p.iso.inv.app (Y ⊗ Z) = _
    rw [← p.tensor]
    exact p.iso.hom_inv_id_app _
  rw [d, show Linear.rightComp k W (𝟙 (Y ⊗ Z)) = LinearMap.id from LinearMap.ext fun f => Category.comp_id f,
    LinearMap.trace_id]

end CatLib.BraidedFusionTrace
