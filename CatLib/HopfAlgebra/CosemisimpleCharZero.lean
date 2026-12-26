/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:58:17 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.FiniteModuleRep.SemisimpleBlocks
public import CatLib.HopfAlgebra.IntegralPairingBaseChange
public import CatLib.LinearAlgebra.ConjugationTrace

/-! # Semisimple Hopf algebras in characteristic zero (EGNO 8.9.11)

Over an algebraically closed field the square of the antipode acts by
conjugation on each simple matrix block. Its trace there is precisely
the squared norm of the simple representation. Summing gives the global
dimension, which is nonzero by EGNO 7.21.12. Base change and the integral
trace criterion then give cosemisimplicity over the original field.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntegralPairing
open CategoryTheory HopfAlgebra Module FiniteModuleRep
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  [IsSemisimpleRing H]
local notation "C" => FiniteModuleRep k H
local notation "I" => SimpleClass (FiniteModuleRep k H)

section Split
variable [IsAlgClosed k]
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid
local instance : FusionCategory k C := semisimpleFusion k H

/-- Example 7.21.4: the ordinary trace of the square of the antipode is
the categorical dimension of the semisimple representation category. -/
theorem trace_antipode_sq_eq_categoricalDim
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) :
    LinearMap.trace k H (antipode k ^ 2) = categoricalDimOfIso k s := by
  classical
  let : Finite I := FiniteAbelianCategory.finite_simples (k := k)
  let := Fintype.ofFinite I
  let B := simpleBlocks k H
  let g (i : I) := bidualAutomorphism (s i)
  let t := LinearMap.piMap (fun i : I => (g i).conj.toLinearMap)
  have c : B.conj (antipode k ^ 2) = t := by
    apply LinearMap.ext
    intro z
    obtain ⟨a,rfl⟩ := B.surjective z
    funext i
    apply LinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := (g i).surjective v
    simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    change simpleBlocks k H (antipode k (antipode k a)) i ((g i) w) =
      (g i) (simpleBlocks k H a i ((g i).symm ((g i) w)))
    rw [LinearEquiv.symm_apply_apply, simpleBlocks_apply, simpleBlocks_apply]
    exact (bidualAutomorphism_comm (s i) a w).symm
  calc LinearMap.trace k H (antipode k ^ 2) = LinearMap.trace k _ (B.conj (antipode k ^ 2)) :=
         (LinearMap.trace_conj' (antipode k ^ 2) B).symm
       _ = ∑ i : I, LinearMap.trace k (Module.End k i.rep.V) (g i).conj.toLinearMap := by
         rw [c]; exact trace_piMap _
       _ = categoricalDimOfIso k s := by
         apply Finset.sum_congr rfl
         intro i _
         exact (trace_conjugation (g i)).trans (squaredNorm_eq_trace_mul k H (s i)).symm

theorem trace_antipode_sq_ne_zero_of_isAlgClosed [CharZero k] :
    LinearMap.trace k H (antipode k ^ 2) ≠ 0 := by
  let s (i : I) : i.rep ≅ (doubleDual C).obj i.rep :=
    (semisimple_iso_doubleDual k (semisimpleModules k H) i.rep).some
  rw [trace_antipode_sq_eq_categoricalDim k H s]
  exact FusionCenter.categoricalDimOfIso_ne_zero k s

end Split

/-- Corollary 8.9.11. No splitting-field or perfect-field assumption on k is needed. -/
theorem cosemisimple_of_semisimple_charZero [CharZero k] : IsCosemisimpleCoalgebra k H :=
  cosemisimple_of_algClosure_trace k H fun _ =>
    trace_antipode_sq_ne_zero_of_isAlgClosed (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] H)

end CatLib.IntegralPairing
