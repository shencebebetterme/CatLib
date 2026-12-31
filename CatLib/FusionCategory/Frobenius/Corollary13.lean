/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:19:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ReferenceReduction
public import CatLib.FusionCategory.Frobenius.Cases
public import CatLib.FusionCategory.Obstruction.Schur
public import CatLib.HopfAlgebra.QuasiRep.PrimeBlocks
public import CatLib.FusionRing.Grading.PrimePower

/-! # Corollary 1.3 for based rings and semisimple quasi-Hopf algebras -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Palcoux
open CategoryTheory External Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-- The basis and its global FP dimension are computed in the given
based ring, using an arbitrary marking by the categorification. -/
theorem corollary13_basedRing_of_proposition41 (spec : Proposition41)
    {I R C : Type*} [Fintype I] [Ring R]
    {B : BasedRingData I R} [Category* C] [FusionCategory ℂ C]
    (Q : Categorification B ℂ C) (pu : IsPseudoUnitary C) (i : I) :
    IsIntegral ℤ (B.globalFPDim / B.fpDim (B.basis i)) := by
  have e : B.globalFPDim = fusionGlobalFPDim (C := C) ℂ := by
    rw [fusionGlobalFPDim_numbering ℂ Q.indices]
    exact Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) (Q.fpDim_basis j)
  rw [e,Q.fpDim_basis]
  exact (divisibility_of_proposition41 spec C).fpDim pu _

/-- The ordinary vector-space dimension of each simple representation
divides the dimension of the algebra in ℕ. No fiber functor is assumed. -/
theorem corollary13_quasiHopf_of_proposition41 (spec : Proposition41)
    {H : Type*} [Ring H] [Algebra ℂ H]
    [FiniteDimensional ℂ H] [IsSemisimpleRing H] {Q : QuasiBialgebra ℂ H}
    (q : Q.IsQuasiHopf) (V : FiniteModuleRep ℂ H) [Simple V] :
    finrank ℂ V.V ∣ finrank ℂ H := by
  obtain ⟨s,bij⟩ := q
  let := Q.monoidalCategory
  let := Q.monoidalPreadditive
  let := s.rigidCategory bij
  let := Q.monoidalLinear
  let := QuasiBialgebra.IsQuasiHopf.fusion s bij
  let := SimpleClass.fintype ℂ (FiniteModuleRep ℂ H)
  have g := QuasiBialgebra.IsQuasiHopf.fusion_dimension s bij
  have r := QuasiBialgebra.IsQuasiHopf.fusion_rank s bij V
  have w : IsWeaklyIntegralFusion (C := FiniteModuleRep ℂ H) ℂ :=
    ⟨finrank ℂ H,by rw [g,Int.cast_natCast]⟩
  have pu := IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral w
  have pos := fusionFPDim_pos_of_nonzero ℂ V (Simple.not_isZero V)
  have h := (divisibility_of_proposition41 spec _).fpDim pu V
  rw [g,r] at h
  rw [r] at pos
  exact dvd_of_integral_natCast_div (by exact_mod_cast pos.ne') h

variable (eg : EsnaultGroechenig) (pure : PureBraids) (sec : OrderedForms) (inj : OrderedBoundary)
include eg pure sec inj

/-- Based-ring version under the four reference inputs. -/
theorem corollary13_basedRing_of_references {I R C : Type*} [Fintype I] [Ring R]
    {B : BasedRingData I R} [Category* C] [FusionCategory ℂ C]
    (Q : Categorification B ℂ C) (pu : IsPseudoUnitary C) (i : I) :
    IsIntegral ℤ (B.globalFPDim / B.fpDim (B.basis i)) :=
  corollary13_basedRing_of_proposition41 (proposition41_of_references eg pure sec inj) Q pu i

/-- Quasi-Hopf version under the four reference inputs. -/
theorem corollary13_quasiHopf_of_references {H : Type*} [Ring H] [Algebra ℂ H]
    [FiniteDimensional ℂ H] [IsSemisimpleRing H] {Q : QuasiBialgebra ℂ H}
    (q : Q.IsQuasiHopf) (V : FiniteModuleRep ℂ H) [Simple V] :
    finrank ℂ V.V ∣ finrank ℂ H :=
  corollary13_quasiHopf_of_proposition41 (proposition41_of_references eg pure sec inj) q V

/-- Kaplansky's sixth conjecture over ℂ, by restricting Corollary 1.3
to the quasi-Hopf structure with trivial associator. -/
theorem kaplanskySixth_of_references {H : Type*} [Ring H] [HopfAlgebra ℂ H]
    [FiniteDimensional ℂ H] [IsSemisimpleRing H] (V : FiniteModuleRep ℂ H) [Simple V] :
    finrank ℂ V.V ∣ finrank ℂ H :=
  corollary13_quasiHopf_of_references eg pure sec inj
    (QuasiBialgebra.ofBialgebra_isQuasiHopf ℂ H) V

end CatLib.Frobenius.Palcoux
