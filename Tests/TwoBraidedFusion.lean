/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:30:13 +08:00
-/
import CatLib.TwoCategory.Gray.Braided.Fusion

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
