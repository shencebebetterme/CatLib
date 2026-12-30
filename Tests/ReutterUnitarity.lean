/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:04:39 +08:00
-/
module

import CatLib.FusionCategory.Unitarity.Equivalences
import CatLib.FusionCategory.Unitarity.Lifting.LatticeExample
import CatLib.FusionCategory.Unitarity.ModuleEquivalences
import CatLib.FusionCategory.Unitarity.Polar.Semisimple
import CatLib.FusionCategory.Unitarity.Braiding.Inverse
import CatLib.FusionCategory.Unitarity.EquivalenceGroupoid.Diagrams
import CatLib.FusionCategory.Unitarity.PositiveNormalization

/-! # Uniqueness of unitary structure for unitarizable fusion categories

David Reutter, arXiv:1906.09710v2. The paper's equivalences and the
extension to arbitrary tensor functors share the bimodule construction.
The finite tensorator argument and the module averaging proof are also checked.
-/

open CatLib CatLib.Unitary

-- Section 1. Dagger categories and positive operators.
#print axioms CStarCategory
#print axioms UnitaryFusionCategory
#print axioms IsUnitaryIso
#print axioms CStarCategory.torsion
#print axioms CStarCategory.unitary_of_pow
#print axioms CStarCategory.add_square
#print axioms CStarCategory.simple_resolution
#print axioms PreservesDagger
#print axioms Unitary.IsUnitary

-- Section 2.1. Proposition 2.3 and Theorem 1.
#print axioms metric
#print axioms dagger_model
#print axioms map_unitary
#print axioms step
#print axioms stitch
#print axioms advance
#print axioms natural_root
#print axioms boundary
#print axioms DavydovYetter.finite_tensorator_classes
#print axioms defect
#print axioms defect_power
#print axioms boundary_normal
#print axioms boundary_commute
#print axioms power_cancel
#print axioms coisometry_of_root
#print axioms Unitary.normalize
#print axioms of_tensor
#print axioms unitary_model
#print axioms replace_tensor
#print axioms replace_braided_tensor
#print axioms isUnitarizable_iff_conjugate
#print axioms isUnitarizable_iff_positive
#print axioms unitary_comparison_transport
#print axioms unique_positive_conjugation
#print axioms unique_positive_normalization
#print axioms Unitary.equivalence

-- Section 2.3. Theorem 2.
#print axioms finite_monoidalTransformations
#print axioms Unitary.adjoint
#print axioms adjoint_monoidal
#print axioms finite_order
#print axioms unitary_comparison

-- Section 2.4. Theorem 5.
#print axioms braided_equivalence

-- Module categories. Theorem 8.
#print axioms Modules.DaggerAction
#print axioms RightExactModuleFunctor.semisimple_of_multifusion
#print axioms Modules.repetition
#print axioms Modules.advance
#print axioms Modules.boundary
#print axioms Modules.defect
#print axioms Modules.defect_power
#print axioms Modules.boundary_normal
#print axioms Modules.boundary_commute
#print axioms TensorCategory.actionMetric_covariant
#print axioms TensorCategory.actionMetric_isIso
#print axioms TensorCategory.unitary_lineators_of_dagger
#print axioms TensorCategory.exists_iso_unitary_leftLinear
#print axioms Modules.normalize
#print axioms Modules.equivalence

-- Sections 1.4–2.1. Polar decomposition and the arbitrary semisimple case.
#print axioms CStarCategory.Positive
#print axioms CStarCategory.Positive.has_root
#print axioms CStarCategory.Positive.intertwine
#print axioms CStarCategory.root_natural
#print axioms CStarCategory.modulus_positive
#print axioms CStarCategory.phase_unitary
#print axioms CStarCategory.polar
#print axioms CStarCategory.root_square_natural
#print axioms CStarCategory.positive_iff
#print axioms CStarCategory.positive_root
#print axioms CStarCategory.natural_polar
#print axioms CStarCategory.dagger_equivalence
#print axioms CStarCategory.Resolution.orthogonal
#print axioms CStarCategory.Resolution.orthogonal_proj
#print axioms CStarCategory.SemisimpleDagger.model
#print axioms structure_quotient
#print axioms phase_left
#print axioms phase_right
#print axioms unitaryPart
#print axioms unitaryPart_unitary
#print axioms PositiveStructure
#print axioms positive_extend
#print axioms polar_structures
#print axioms HasPolarFactorization
#print axioms categorified_polar
#print axioms semisimple_of_sums
#print axioms dagger_model_unique
#print axioms semisimple_polar
#print axioms semisimple_equivalence

-- Automatic unitarity for Corollary 6. Galindo, Theorem 3.2.
#print axioms order_bound
#print axioms Crossing.maximum
#print axioms Crossing.tensor_bend
#print axioms Crossing.contraction
#print axioms Crossing.simple_unitary
#print axioms automatic_braiding

-- Corollaries 3, 6 and 7.
#print axioms EquivalenceGroupoid.Obj.unitary_braid
#print axioms EquivalenceGroupoid.Obj.surjective
#print axioms EquivalenceGroupoid.Cell.unitary
#print axioms EquivalenceGroupoid.bicategory
#print axioms EquivalenceGroupoid.forget
#print axioms EquivalenceGroupoid.replace
#print axioms EquivalenceGroupoid.local_equivalence
#print axioms EquivalenceGroupoid.biequivalence
#print axioms EquivalenceGroupoid.quasiInverse
#print axioms EquivalenceGroupoid.all_equivalences
#print axioms EquivalenceGroupoid.exists_equivalence_iff
#print axioms EquivalenceGroupoid.diagram_biequivalence
#print axioms EquivalenceGroupoid.unitaryDiagram
#print axioms EquivalenceGroupoid.simultaneous_comparison

-- R731–735. The acting, source and target hom universes may differ.
#print axioms Unitary.replace_equivalence
#print axioms Unitary.unique_over
#print axioms replace_braided
#print axioms replace_braided_equivalence
#print axioms AdmitsCStarNorm.toCStarCategory
#print axioms CatLib.TensorCategory.IsUnitaryFusion.admitsCStarNorm
#print axioms positiveRepresentative_iff
#print axioms polar_representatives
#print axioms Modules.replace_equivalence
#print axioms IsModuleNatTrans.iff_oplax
#print axioms MultiplierGauge.exists_unitary_gauge_iff
#print axioms CatLib.TensorCategory.VecG.unitarizable_iff
#print axioms CatLib.TensorCategory.VecG.lattice_obstruction
#print axioms CatLib.TensorCategory.VecG.infinite_simpleClass

section
open CategoryTheory MonoidalCategory Modules
universe w v t

-- Choosing the norm preserves the specified dagger by reduction.
example {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    [d : DaggerCategory C] [AdmitsCStarNorm C] :
    (AdmitsCStarNorm.toCStarCategory C).toDaggerCategory = d := rfl

-- Only the source of the equivalence needs a semisimple decomposition.
example {C D : Type*} [Category.{w} C] [Category.{v} D]
    [Abelian C] [Linear ℂ C] [CStarCategory C] [LocallyFinite ℂ C]
    [Preadditive D] [Linear ℂ D] [CStarCategory D]
    [MonoidalCategory C] [UnitaryMonoidalCategory C]
    [MonoidalCategory D] [UnitaryMonoidalCategory D]
    (s : ∀ X : C, IsFiniteSemisimple X)
    (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence] [F.Additive] [F.Linear ℂ] :
    ∃ (G : C ⥤ D) (_ : G.Monoidal) (P : D ⥤ D) (_ : P.Monoidal) (i : F ≅ G ⋙ P),
      IsUnitary G ∧ UnitaryEssSurj G ∧ P.IsEquivalence ∧ i.hom.IsMonoidal := by
  let := CatLib.TensorCategory.IsSemisimpleCStarCategory.ofExisting C s
  obtain ⟨G,m,P,n,i,⟨_,_,_,u,r⟩,p,t⟩ :=
    polar_representatives (CatLib.TensorCategory.IsSemisimpleCStarCategory.semisimpleDagger C) F
  obtain ⟨_,j,_,_⟩ := (positiveRepresentative_iff P).mp p
  exact ⟨G,m,P,n,i,u,r,Functor.isEquivalence_of_iso j.symm,t⟩

example {C M N : Type*} [Category.{w} C] [Category.{v} M] [Category.{t} N]
    [UnitaryFusionCategory C] [Abelian M] [Linear ℂ M] [Abelian N] [Linear ℂ N]
    [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    [CStarCategory M] [CStarCategory N] [DaggerAction C M] [DaggerAction C N]
    [FiniteAbelianCategory ℂ M] [FiniteAbelianCategory ℂ N]
    [LinearModuleCategory C M ℂ] [LinearModuleCategory C N ℂ]
    (sM : ∀ m : M, IsFiniteSemisimple m) (sN : ∀ n : N, IsFiniteSemisimple n)
    (E : ModuleEquivalence C M N) :
    ∃ G : ModuleEquivalence C M N, Nonempty (E.toModuleFunctor ≅ G.toModuleFunctor) ∧
      PreservesDagger G.toFunctor ∧ ∀ (X : C) (m : M), IsUnitaryIso
        (Functor.LeftLinear.μₗIso G.toFunctor X m) :=
  Modules.equivalence sM sN E

example {C D : Type*} [Category.{w} C] [Category.{v} D]
    [UnitaryFusionCategory C] [UnitaryFusionCategory D] [BraidedCategory C] [BraidedCategory D]
    (E : LinearBraidedEquivalence ℂ C D) (Y : D) :
    ∃ (G : LinearBraidedEquivalence ℂ C D) (i : E.equiv.functor ≅ G.equiv.functor) (X : C)
        (e : G.equiv.functor.obj X ≅ Y),
      i.hom.IsMonoidal ∧ IsUnitary G.equiv.functor ∧ IsUnitaryIso e := by
  obtain ⟨G,i,h,u,s⟩ := replace_braided_equivalence E
  obtain ⟨X,e,t⟩ := s Y
  exact ⟨G,i,X,e,h,u,t⟩

end


section
open CategoryTheory

-- No fullness, faithfulness or common universe is supplied.
example {C D : Type*} [Category* C] [Category* D]
    [UnitaryFusionCategory C] [UnitaryFusionCategory D] (F : C ⥤ D)
    [F.Monoidal] [F.Additive] [F.Linear ℂ] :
    ∃! w : ∀ X, F.obj X ≅ F.obj X,
      (∀ X, CStarCategory.Positive (w X).hom) ∧ IsUnitary (TensorCategory.conjFunctor F w) :=
  unique_positive_conjugation F

open EquivalenceGroupoid

-- The original groupoid and all tensor functors are both available.
example (b : Bool) : TwoCategory.IsBiequivalence (EquivalenceGroupoid.forget b .all).toPseudofunctor :=
  biequivalence b .all

example (b : Bool) : TwoCategory.IsBiequivalence (EquivalenceGroupoid.forget b).toPseudofunctor :=
  biequivalence b

end
