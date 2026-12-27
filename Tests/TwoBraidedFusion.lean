/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:30:13 +08:00
-/
import CatLib.TwoCategory.Gray.Braided.Residual

noncomputable section
open CategoryTheory CategoryTheory.Bicategory CatLib CatLib.TwoCategory
open CatLib.TwoCategory.Gray
attribute [local instance] Abelian.hasFiniteBiproducts

variable {B : Type*} [Bicategory B] [Strict B]
  {k : Type*} [Field k] [IsAlgClosed k]
  [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
  {G : MonoidStructure B} (C : BraidedFusion k G)

example : SymmetricFusionCategory k (EndMonoidal G.unit) := C.omega

example : (C.omega.toBraidedFusionCategory.braided) = G.braided := rfl

example [CharZero k] :
    letI := C.fusion.finite
    letI := endRigid G.unit
    letI := G.braided
    letI := C.fusion.braidedLoops
    C.canonicalRibbon.IsModular k ↔ Nat.card (SimpleClass (EndMonoidal G.unit)) = 1 :=
  C.omega_modular_iff_rank_one _

example (h : IsFusion k G)
    (nd : letI := G.braided; IsMugerNondegenerate (EndMonoidal G.unit))
    (many : 1 < Nat.card (SimpleClass (EndMonoidal G.unit))) : IsEmpty (Braiding G) :=
  h.no_braiding_of_nondegenerate_loops nd many

#print axioms IsFusion.braidedLoops
#print axioms IsFusion.omega_muger_iff_of_symmetry
#print axioms IsFusion.omega_modular_iff_of_symmetry
#print axioms rank_sMatrix_of_centralizes
#print axioms BraidedFusion.omega
#print axioms BraidedFusion.omega_muger_iff
#print axioms BraidedFusion.omega_modular_iff_rank_one
#print axioms BraidedFusion.omega_modular_iff_vec
#print axioms BraidedFusion.omega_sMatrix_rank
#print axioms BraidedFusion.canonicalRibbon
#print axioms BraidedFusion.canonical_modular_iff
#print axioms IsFusion.no_braiding_of_nondegenerate_loops


example [CharZero k] (S : FiniteSupergroup)
    (h : letI := G.braided; S.Presents k (EndMonoidal G.unit)) (p : S.parity = 1) :
    letI := G.braided
    ∃ (A : EndMonoidal G.unit) (m : MonObj A) (_ : IsConnectedEtaleAlgebraObject k A)
      (s : SeparableSplitting m), SimpleObject s.target ∧
        Subsingleton (SimpleClass (G.unit ⟶ s.target)) :=
  C.no_fermions_iff_rank_one_condensation.mp (fun f => (C.fermions_iff_nontrivial_parity h).mp f p)

#print axioms SeparableSplitting.simple_of_connected
#print axioms LocalModules.anisotropic_iff_maximal
#print axioms isTannakian_iff_full_condensation
#print axioms IsFusion.exists_maximal_condensation
#print axioms IsFusion.full_iff_unique_arrow
#print axioms BraidedFusion.pointParticles
#print axioms BraidedFusion.fermions_iff_nontrivial_parity
#print axioms BraidedFusion.hasEmergentFermions_iff
#print axioms BraidedFusion.no_fermions_of_odd
#print axioms BraidedFusion.no_fermions_iff_rank_one_condensation
#print axioms BraidedFusion.residual_dichotomy
