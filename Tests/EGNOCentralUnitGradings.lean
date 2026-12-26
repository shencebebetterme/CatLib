/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 06:06:34 +08:00
-/
import CatLib.FusionCategory.Grading.PrimeDeequivariantization

open CategoryTheory MonoidalCategory CatLib
open scoped Classical
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

example {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Finite G]
    [NeZero (Nat.card G : k)] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] (F : FDRep k G ⥤ Center C) [F.Monoidal]
    (ff : F.FullyFaithful) (h : ∀ X, IsSumOfTensorUnits (F.obj X).1)
    (hp : (Nat.card G).Prime) : ∃ γ : FusionGrading k C G, γ.IsFaithful :=
  FiniteGroupRepresentations.exists_grading_of_prime_central_rep F ff h hp

example {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    {C : Type*} [Category* C] [BraidedFusionCategory k C] (F : FDRep k G ⥤ C)
    [F.Braided] [F.Additive] [F.Linear k] [F.Full] [F.Faithful]
    (nd : IsMugerNondegenerate C) (hp : (Nat.card G).Prime) :
    letI := RightModules.fusion k (Deequivariantization.algebra F).X
      (Deequivariantization.functionAlgebra_connectedEtale F)
    letI := SimpleClass.fintype k (Deequivariantization.Modules F)
    ∃ γ : FusionGrading k (Deequivariantization.Modules F) G, γ.IsFaithful :=
  Deequivariantization.exists_grading_of_prime F nd hp

#print axioms Deequivariantization.free_isSumOfTensorUnits
#print axioms Deequivariantization.exists_grading_of_prime
#print axioms TensorIdentityAut.eq_of_centralUnit_iso
#print axioms TensorIdentityAut.exists_cyclic_grading
#print axioms TensorIdentityAut.exists_prime_grading_of_unit_lift
#print axioms exists_prime_grading_of_central_embedding
#print axioms FiniteGroupRepresentations.pointed_of_commutative
#print axioms FiniteGroupRepresentations.exists_grading_of_prime_central_rep
