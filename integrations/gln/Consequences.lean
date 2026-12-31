/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:44:17 +08:00
-/
import integrations.gln.FrobeniusDivisibility
import CatLib.FusionCategory.Frobenius.WeightedBraidSplitting
import CatLib.HopfAlgebra.FiniteModuleRep.SimpleDegrees
import Lean.Util.CollectAxioms

/-! # Braid lattices, categorical quotients and the degree of a simple representation

Applications of the arithmetic proof. The only assumptions on the categories
and algebras below are the ones occurring in each statement.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open CategoryTheory FusionCenter Palcoux Module
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

theorem pure_braids : External.PureBraids :=
  Growth.pure_braids Tripod.weighted_pentagons ordered_weights

theorem braid_splitting (C : Type 1) [Category.{0} C] [BraidedFusionCategory ℂ C] :
    Disk.Slots.BraidSplitting C :=
  Disk.Slots.braid_iff_pure.mpr (pure_braids C)

/-- One number field for all words in a braided fusion category. -/
theorem corollary45 (C : Type 1) [Category.{0} C] [BraidedFusionCategory ℂ C] :
    UniformBraidLattices C :=
  Palcoux.corollary45 C Gln.proposition41 pure_braids

theorem central_bounds : AllCentralBounds :=
  central_bounds_of_proposition41 Gln.proposition41

/-- All three assertions of Theorem 1.1. A pivot is quantified only
in the last clause. The category may have arbitrary universes. -/
theorem theorem11_full {C : Type*} [Category* C] [FusionCategory ℂ C]
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (X : C) [Simple X] (u : X ≅ (doubleDual C).obj X) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) ∧
    IsIntegral ℤ (categoricalDimOfIso ℂ s / (Real.sqrt (squaredNormOfIso ℂ u).re : ℂ)) ∧
    ∀ p : PivotalStructure C, IsIntegral ℤ (categoricalDimOfIso ℂ s / pivotalDimension ℂ p X) := by
  let := SimpleClass.fintype ℂ C
  have h := Gln.divisibility C
  exact ⟨h s X u,(squared_iff_positive_root _ X u).mp (h s X u),fun p => h.pivotal p s X⟩

/-- The 1-Isaacs assertion, with an arbitrary virtual class in the numerator. -/
theorem one_isaacs {C : Type*} [Category* C] [FusionCategory ℂ C]
    (p : PivotalStructure C) (χ : GrothendieckRing C →+* ℂ) (X : C) [Simple X]
    (x : GrothendieckRing C) :
    IsIntegral ℤ (TensorCategory.globalDim ℂ C * χ x / pivotalDimension ℂ p X) :=
  isaacs_of_pivotal_ratio p χ X x ((Gln.theorem11_intrinsic X).2.2 p)

theorem proposition91 {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (X : C) [Simple X] :
    IsIntegral ℤ ((LocalChain.ambientAdjoint C).categoricalDim / (positiveNorm X : ℂ)) ∧
    (IsPseudoUnitary C → IsIntegral ℤ ((LocalChain.ambientAdjoint C).fpDim / fusionFPDim ℂ X)) :=
  LocalChain.proposition91_of_theorem11 (fun E _ _ => Gln.divisibility E) X

/-- The basis and its global FP dimension are computed in the given
based ring, using an arbitrary marking by the categorification. -/
theorem corollary13_basedRing {I R C : Type*} [Fintype I] [Ring R]
    {B : BasedRingData I R} [Category* C] [FusionCategory ℂ C]
    (Q : Categorification B ℂ C) (pu : IsPseudoUnitary C) (i : I) :
    IsIntegral ℤ (B.globalFPDim / B.fpDim (B.basis i)) :=
  Palcoux.corollary13_basedRing_of_proposition41 Gln.proposition41 Q pu i

/-- The ordinary vector-space dimension of each simple representation
divides the dimension of the algebra in ℕ. No fiber functor is assumed. -/
theorem corollary13_quasiHopf {H : Type*} [Ring H] [Algebra ℂ H]
    [FiniteDimensional ℂ H] [IsSemisimpleRing H] {Q : QuasiBialgebra ℂ H}
    (q : Q.IsQuasiHopf) (V : FiniteModuleRep ℂ H) [Simple V] :
    finrank ℂ V.V ∣ finrank ℂ H :=
  Palcoux.corollary13_quasiHopf_of_proposition41 Gln.proposition41 q V

/-- Kaplansky's sixth conjecture over ℂ, by restricting Corollary 1.3
to the quasi-Hopf structure with trivial associator. -/
theorem kaplanskySixth {H : Type*} [Ring H] [HopfAlgebra ℂ H]
    [FiniteDimensional ℂ H] [IsSemisimpleRing H] (V : FiniteModuleRep ℂ H) [Simple V] :
    finrank ℂ V.V ∣ finrank ℂ H :=
  corollary13_quasiHopf
    (QuasiBialgebra.ofBialgebra_isQuasiHopf ℂ H) V

/-- Corollary 1.3 for an ordinary left module in any universe.
Its finite dimensionality follows from simplicity. -/
theorem corollary13_module {H : Type*} [Ring H] [Algebra ℂ H]
    [FiniteDimensional ℂ H] [IsSemisimpleRing H] {Q : QuasiBialgebra ℂ H}
    (q : Q.IsQuasiHopf) (V : Type*) [AddCommGroup V] [Module ℂ V] [Module H V]
    [IsScalarTower ℂ H V] (hv : IsSimpleModule H V) :
    finrank ℂ V ∣ finrank ℂ H := by
  obtain ⟨X,sX,e⟩ := FiniteModuleRep.simple_degree (k := ℂ) V hv
  rw [e]
  exact corollary13_quasiHopf q X

theorem quasiHopf_frobeniusType {H : Type*} [Ring H] [Algebra ℂ H]
    [FiniteDimensional ℂ H] [IsSemisimpleRing H] {Q : QuasiBialgebra ℂ H}
    (q : Q.IsQuasiHopf) : Algebra.IsOfFrobeniusType ℂ H :=
  FiniteModuleRep.isOfFrobeniusType_of_degrees fun X _ => corollary13_quasiHopf q X

/-- Kaplansky's sixth conjecture over ℂ in the library's algebraic formulation. -/
theorem hopf_frobeniusType (H : Type*) [Ring H] [HopfAlgebra ℂ H]
    [FiniteDimensional ℂ H] [IsSemisimpleRing H] : Algebra.IsOfFrobeniusType ℂ H :=
  quasiHopf_frobeniusType (QuasiBialgebra.ofBialgebra_isQuasiHopf ℂ H)

theorem simple_degree_dvd (H : Type*) [Ring H] [HopfAlgebra ℂ H]
    [FiniteDimensional ℂ H] [IsSemisimpleRing H]
    (V : Type*) [AddCommGroup V] [Module ℂ V] [Module H V]
    [IsScalarTower ℂ H V] (hv : IsSimpleModule H V) :
    finrank ℂ V ∣ finrank ℂ H :=
  corollary13_module (QuasiBialgebra.ofBialgebra_isQuasiHopf ℂ H) V hv

open Lean in
run_cmd do
  for name in [``Gln.pure_braids, ``Gln.braid_splitting, ``Gln.corollary45,
      ``Gln.central_bounds, ``Gln.theorem11_full, ``Gln.one_isaacs,
      ``Gln.proposition91, ``Gln.corollary13_basedRing, ``Gln.corollary13_quasiHopf,
      ``Gln.kaplanskySixth, ``Gln.corollary13_module, ``Gln.quasiHopf_frobeniusType,
      ``Gln.hopf_frobeniusType, ``Gln.simple_degree_dvd] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
