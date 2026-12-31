/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:36:28 +08:00
-/
import integrations.gln.FieldDivisibility
import CatLib.FusionCategory.Frobenius.QuasiWeakDimensions
import Lean.Util.CollectAxioms

/-! # The pivotal character quotient and weakly integral FP dimensions -/

noncomputable section
namespace CatLib.Frobenius.Gln
open CategoryTheory FusionCenter Module
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [FusionCategory k C]

/-- In particular take the class of the denominator object for 1-Isaacs. -/
theorem one_isaacs_charZero (p : PivotalStructure C) (χ : GrothendieckRing C →+* k)
    (X : C) [Simple X] (x : GrothendieckRing C) :
    IsIntegral ℤ (TensorCategory.globalDim k C * χ x / pivotalDimension k p X) :=
  Fields.NormDivisibility.isaacs k (Gln.norm_divisibility_charZero k C) p χ X x

theorem weak_dimension_charZero (weak : IsWeaklyIntegralFusion (C := C) k) (X : C) [Simple X] :
    IsIntegral ℤ (fusionGlobalFPDim (C := C) k / fusionFPDim k X) :=
  Fields.weak_dimension k Gln.proposition41 weak X

theorem simple_dimension_dvd_charZero (X : C) [Simple X] {d N : ℕ} (hd : fusionFPDim k X = d)
    (hN : fusionGlobalFPDim (C := C) k = N) : d ∣ N :=
  Fields.degree_dvd k Gln.proposition41 X hd hN

theorem corollary13_basedRing_charZero {I R : Type*} [Fintype I] [Ring R] {B : BasedRingData I R}
    (Q : Categorification B k C) (weak : B.IsWeaklyIntegral) (i : I) :
    IsIntegral ℤ (B.globalFPDim / B.fpDim (B.basis i)) :=
  Fields.based_ring k Gln.proposition41 Q weak i

theorem based_degree_dvd_charZero {I R : Type*} [Fintype I] [Ring R] {B : BasedRingData I R}
    (Q : Categorification B k C) (i : I) {d N : ℕ} (hd : B.fpDim (B.basis i) = d)
    (hN : B.globalFPDim = N) : d ∣ N :=
  Fields.based_degree_dvd k Gln.proposition41 Q i hd hN

/-- A proof through the fusion table independent of the specialization of
quasi-Hopf structural constants. -/
theorem quasi_degree_via_table {H : Type*} [Ring H] [Algebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H] {Q : QuasiBialgebra k H}
    (h : Q.IsQuasiHopf) (V : FiniteModuleRep k H) [Simple V] : finrank k V.V ∣ finrank k H :=
  Fields.quasi_degree Gln.proposition41 h V

open Lean in
run_cmd do
  for name in [``Gln.one_isaacs_charZero, ``Gln.weak_dimension_charZero, ``Gln.corollary13_basedRing_charZero,
      ``Gln.simple_dimension_dvd_charZero, ``Gln.based_degree_dvd_charZero, ``Gln.quasi_degree_via_table] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
