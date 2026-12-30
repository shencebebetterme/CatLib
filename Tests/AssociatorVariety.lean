/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:30:22 +08:00
-/
import CatLib.FusionCategory.Deformation.AssociatorOrbit
import CatLib.FusionCategory.Deformation.AssociatorEquivalence
import CatLib.FusionCategory.Deformation.AssociatorFiniteness

/-! # Clients of the polynomial associator scheme -/

open CategoryTheory CatLib CatLib.FusionMultiplicity CatLib.FusionMultiplicity.Rules

section Small
variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M] (N : Rules I M)
    (k K : Type) [Field k] [Field K] [Algebra k K]

example : Algebra.FinitePresentation ℤ (N.AssociatorAlgebra ℤ) :=
  N.associatorAlgebra_finitePresentation ℤ

example (x : N.associatorVariety k K) :
    Nonempty (MonoidalCategory (N.associatorVarietyEquiv k K x).Space) := ⟨inferInstance⟩

example (x : N.associatorVariety k K) {n : ℕ} (e : Fin n ≃ I) (a b c : Fin n) :
    categoryTable K ((N.associatorVarietyEquiv k K x).numbering e) a b c =
      Fintype.card {i : M // N.allows (e a) (e b) (e c) i} :=
  (N.associatorVarietyEquiv k K x).categoryTable_numbering e a b c

example (R : Type) [CommRing R] [Algebra k R] (A : N.Recoupling R) :
    (N.universalAssociator k).map (A.specialize k).toRingHom = A :=
  (N.associatorAlgebraEquiv k R).apply_symm_apply A

#print axioms associatorIdeal_fg
#print axioms mem_associatorVariety
#print axioms associatorVarietyEquiv
#print axioms associatorAlgebra_finitePresentation
#print axioms universalAssociator
#print axioms associatorAlgebraEquiv
#print axioms associatorAlgebraEquiv_comp
#print axioms Recoupling.coordinates_injective
#print axioms Recoupling.blockPentagon

example (g h : N.VertexGauge k) (A : N.Recoupling k) :
    (g * h) • A = g • (h • A) := mul_smul _ _ _

example (g : N.VertexGauge k) (A : N.Recoupling k) (a b c d x y : I) :
    (g • A).forward a b c d x y * (N.rightGauge k a b c d y g).val =
      (N.leftGauge k a b c d x g).val * A.forward a b c d x y := by
  rw [Recoupling.smul_forward,gaugeForward,Slots.changeBasis_intertwines]

#print axioms BlockPentagon.transport
#print axioms BlockEquations.gauge
#print axioms vertexGaugeAction

example : Algebra.FormallySmooth k (N.GaugeAlgebra k) := N.gaugeAlgebra_formallySmooth k
example : IsDomain (N.GaugeAlgebra k) := N.gaugeAlgebra_isDomain k

example (A : N.Recoupling k) (u : N.VertexGauge K) :
    (gaugeSpecialize k u).comp A.orbitMap =
      (u • A.map (algebraMap k K)).specialize k :=
  A.specialize_comp_orbitMap u

example (A : N.Recoupling k) : (N.gaugeIdentity k).comp A.orbitMap = A.specialize k :=
  A.gaugeIdentity_comp_orbitMap

#print axioms gaugeAlgebra_finitePresentation
#print axioms gaugeAlgebra_formallySmooth
#print axioms gaugeAlgebra_isDomain
#print axioms gaugeAlgebraEquiv
#print axioms Recoupling.map_smul
#print axioms Recoupling.specialize_comp_orbitMap
#print axioms Recoupling.gaugeIdentity_comp_orbitMap

example (u : N.VertexGauge k) (A : N.Recoupling k) :
    (VertexGauge.equivalence u A).functor.Monoidal := inferInstance

example (A B : N.Recoupling k) (h : B ∈ MulAction.orbit (N.VertexGauge k) A) :
    ∃ E : A.Space ≌ B.Space, E.functor.Linear k ∧ Nonempty E.functor.Monoidal :=
  A.equivalent_of_mem_orbit h

#print axioms VertexGauge.equivalence_monoidal
#print axioms Recoupling.equivalent_of_mem_orbit

section Families
universe u
variable {R : Type*} [Ring R] {B : BasedRingData I R} [IsAlgClosed k]
    {J : Type*} (X : J → Type u) [∀ j, Category.{0} (X j)] [∀ j, FusionCategory k (X j)]
    (F : ∀ j, Categorification B k (X j))

example (h : ∀ j, (F j).associator.InfinitesimallyRigid) :
    ∃ T : Finset J, ∀ i, ∃ j ∈ T, (F j).BasedEquivalent (F i) :=
  Categorification.finite_family_of_infinitesimallyRigid F h

example (h : ∀ {C : Type u} [Category.{0} C] [FusionCategory k C]
    (Q : Categorification B k C), Q.associator.InfinitesimallyRigid) :
    Finite (Quotient (Categorification.modelSetoid.{u,0} B k)) :=
  Categorification.finite_quotient_of_infinitesimallyRigid B k h

#print axioms Categorification.basedEquivalent_of_mem_orbit
#print axioms Categorification.finite_family_of_infinitesimallyRigid
#print axioms Categorification.finite_of_infinitesimallyRigid
#print axioms Categorification.finite_quotient_of_infinitesimallyRigid

end Families

end Small

section Graded
universe z
variable {I : Type z} {M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    (N : Rules I M) (k : Type z) [Field k]

section Reconstruction
variable {C : Type*} [Category.{z} C] [FusionCategory k C]

example (P : N.Presentation k C) : Nonempty P.realization.functor.Monoidal := ⟨inferInstance⟩

example (e : I ≃ SimpleClass C) (split : IsSplit k C)
    (h : ∀ a b c, fusionMultiplicity k (e a).rep (e b).rep (e c).rep =
      Fintype.card {m : M // N.allows a b c m}) :
    ∃ (A : N.Recoupling k) (E : A.Space ≌ C), E.functor.Linear k ∧
      Nonempty E.functor.Monoidal ∧ ∀ i, Nonempty (E.functor.obj (GradedVec.line k i) ≅ (e i).rep) :=
  N.exists_recoupling_of_multiplicities k e split h

example (D : N.Recoupling k) (d : I → I) (hd : Function.Involutive d)
    (hv : ∀ a i, N.allows (d a) a N.unit i = decide (i = N.unitSlot)) :
    Nonempty (RigidCategory D.Space) ↔
      ∀ a, IsUnit (D.F a (d a) a a N.vacuum N.vacuum) :=
  D.nonempty_rigid_iff_vacuum_unit d hd hv

#print axioms Rules.line_map
#print axioms Recoupling.rigidFormOfUnit
#print axioms Recoupling.nonempty_rigid_iff_vacuum_unit
#print axioms Recoupling.categoryRule_simpleClassEquiv
#print axioms Presentation.normalized_triangle
#print axioms Presentation.coeff_pentagon
#print axioms Presentation.recoupling
#print axioms Presentation.realization_monoidal
#print axioms exists_recoupling_of_multiplicities
#print axioms exists_associatorPoint_of_multiplicities

end Reconstruction

section BasedRing
variable {R : Type*} [Ring R] {B : BasedRingData I R}

set_option backward.isDefEq.respectTransparency false in
example (h : B.IsUnital) (D : (B.recouplingRules h).Recoupling k) (a b c : I) :
    categoryRule k D.Space (GradedVec.simpleClassEquiv k a) (GradedVec.simpleClassEquiv k b)
      (GradedVec.simpleClassEquiv k c) = (B.coeff a b c).toNat :=
  B.categoryRule_recoupling h D a b c

variable {C : Type*} [Category.{z} C] [FusionCategory k C] [IsAlgClosed k]
    (Q : Categorification B k C)

example : Nonempty (FusionCategory k Q.associator.Space) := ⟨Q.associatorFusion⟩
example : Nonempty Q.associatorEquivalence.functor.Monoidal := ⟨inferInstance⟩
example (h : B.IsUnital) : Nonempty ((B.recouplingRules h).Recoupling k) := ⟨Q.associator⟩

example : Q.rigidRecoupling.data = Q.associator := rfl
example : Nonempty (FusionCategory k Q.rigidRecoupling.Space) := ⟨Q.rigidRecoupling.fusion⟩

#print axioms PositiveBasis.card_slots
#print axioms PositiveBasis.categoryRule_recoupling
#print axioms BasedRingData.unique_vacuum
#print axioms Categorification.rigidRecoupling
#print axioms Categorification.coeff_eq_multiplicity
#print axioms Categorification.associatorFusion
#print axioms Categorification.exists_recoupling

end BasedRing

end Graded
