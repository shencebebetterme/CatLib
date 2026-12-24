/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:26:45 +08:00
-/
import papers.P1977_Takeuchi_ComoduleMoritaTheorems.Main
import papers.P2012_LopezFranco_TensorProducts.Main
import papers.P2008_Day_Pastro_FrobeniusMonoidalFunctors.Main
import papers.P2011_McCurdy_GraphicalTannakaDuality.Main
import papers.P1992_Majid_QuasiHopfTannakaKrein.Main
import papers.P1987_Drinfeld_QuantumGroups.Main
import papers.P1989_Drinfeld_QuasiHopfAlgebras.Main
import papers.P2002_Schauenburg_FiniteQuasiHopfAlgebras.Main
import papers.P1989_Nichols_Zoeller_HopfAlgebraFreeness.Main
import papers.P1988_Larson_Radford_CosemisimpleHopfAlgebras.Main
import CatLib.HopfAlgebra.QuasiRep.NicholsZoellerRight

/-! # Applications of the reconstruction reader -/

open CategoryTheory CatLib

universe u

section Comodules
variable (k : Type u) [Field k] (C : Type*) [Category* C] [Abelian C] [Linear k C]
    [EssentiallySmall.{u} C] [LocallyFinite k C]

-- Splitting gives a pointed presentation.
example (h : IsSplit k C) :
    ∃ A : Type u, ∃ (_ : AddCommGroup A) (_ : Module k A) (_ : Coalgebra k A),
      IsPointedCoalgebra k A ∧ Nonempty (C ≌ FiniteRightComodule k A) := by
  obtain ⟨A, a, m, c, p, e, _⟩ := exists_pointedCoalgebra_of_split k C h
  exact ⟨A, a, m, c, p, ⟨e⟩⟩

-- Over any field the Deligne square exists and stays locally finite.
example :
    ∃ (P : Type (u+1)) (_ : Category.{u} P) (_ : Abelian P) (_ : Linear k P),
      LocallyFinite k P ∧ Nonempty (DeligneTensorProduct.{u,u} k C C P) := by
  obtain ⟨P, c, a, l, _, f, p⟩ := exists_deligneTensorProduct_of_locallyFinite.{u,u} k C C
  exact ⟨P, c, a, l, f, p⟩
end Comodules

section Duality
variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
    {F G : C ⥤ D} [F.LaxMonoidal] [F.OplaxMonoidal] [G.LaxMonoidal] [G.OplaxMonoidal]
    [IsFrobeniusMonoidal F] [IsFrobeniusMonoidal G]
    (a : F ⟶ G) [a.IsMonoidal] [IsComonoidal a]

example (X Y : C) [ExactPairing X Y] {Z : D} (b c : Z ⟶ F.obj X)
    (h : b ≫ a.app X = c ≫ a.app X) : b = c := by
  letI := isIso_app_of_pairing a X Y
  exact (cancel_mono (a.app X)).mp h

example [RightRigidCategory C] : Nonempty (F ≅ G) := by
  letI := isIso_of_monoidal_comonoidal a
  exact ⟨asIso a⟩
end Duality

section Quasi
variable {k H : Type*} [Field k] [Ring H] [Algebra k H] [FiniteDimensional k H]
    (Q : QuasiBialgebra k H)

-- One side of duals forces the other via the quasi-antipode on H itself.
example :
    letI := Q.monoidalCategory
    RightRigidCategory (FiniteModuleRep k H) → Nonempty (RigidCategory (FiniteModuleRep k H)) := by
  letI := Q.monoidalCategory
  intro d
  exact Q.isQuasiHopf_iff_rigid.mp (Q.isQuasiHopf_iff_rightRigid.mpr ⟨d⟩)

example :
    letI := Q.monoidalCategory
    RightRigidCategory (FiniteModuleRep k H) → ∃ s : QuasiAntipode Q, Function.Bijective s.S := by
  letI := Q.monoidalCategory
  intro d
  let s := Q.quasiAntipodeOfRightRigid d
  exact ⟨s, s.bijective⟩
end Quasi

section Hopf
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

example : Module.finrank k H ∣ Module.finrank k (QuantumDouble.Presented k H) := by
  rw [QuantumDouble.finrank_presented, sq]
  exact dvd_mul_right _ _

example {B : Type*} [Ring B] [HopfAlgebra k B] (f : B →ₐc[k] H) (hf : Function.Injective f) :
    Module.finrank k B ∣ Module.finrank k (QuantumDouble.Presented k H) := by
  rw [QuantumDouble.finrank_presented, sq]
  exact dvd_mul_of_dvd_left (finrank_dvd_of_injective_bialgHom_of_field k f hf) _

-- No dimension bound on the relative module and no restriction on the field.
example {B M : Type*} [Ring B] [HopfAlgebra k B] [AddCommGroup M] [Module k M]
    [Module B M] [IsScalarTower k B M] (f : B →ₐc[k] H) (hf : Function.Injective f)
    (δ : LeftCoaction k H M) (h : RelativeHopfModule.Compatible f δ) :
    Module.Free B M :=
  RelativeHopfModule.free f δ hf h

-- Both module structures over the original field, with no finiteness input on B.
example {B : Type*} [Ring B] [HopfAlgebra k B] (f : B →ₐc[k] H) (hf : Function.Injective f) :
    letI := Module.compHom H f.toAlgHom.toRingHom
    letI := Module.compHom H (RingHom.op f.toAlgHom.toRingHom)
    Module.Free B H ∧ Module.Free Bᵐᵒᵖ H :=
  ⟨free_of_injective_bialgHom_of_field k f hf, free_right_of_injective_bialgHom k f hf⟩

example [CharZero k] (h : IsCosemisimpleCoalgebra k H) (X : FiniteModuleRep k H) :
    IsSemisimpleRing H ∧ IsFiniteSemisimple X := by
  have hs := (IntegralPairing.cosemisimple_iff_involutive k H).mp h
  exact ⟨(IntegralPairing.semisimple_pair_of_involutive k H hs).1,
    (IntegralPairing.cosemisimple_iff_semisimple_representations k H).mp h X⟩
end Hopf

/-! ## Axiom audit -/

#print axioms MatrixCoefficient.isIso_app_of_end_dimension
#print axioms MatrixCoefficient.simpleEnd_unique
#print axioms exists_coalgebraPresentation_with_dimensions
#print axioms coalgebra_unique_of_end_dimensions
#print axioms exists_pointedCoalgebra_of_split
#print axioms exists_pointedCoalgebra
#print axioms pointedCoalgebra_unique_of_presentations
#print axioms FiniteRightComodule.deligne
#print axioms SimpleLine.finite_of_simple
#print axioms SimpleLine.faithful_of_simple
#print axioms RestrictedHom.repEquiv
#print axioms RestrictedHom.finrank_end_of_split
#print axioms RestrictedHom.exists_endFunctor
#print axioms exists_endSpace_functor
#print axioms exists_coalgebraPresentation
#print axioms exists_deligneTensorProduct_of_locallyFinite
#print axioms exists_deligneTensorProduct_of_split
#print axioms exists_deligneTensorProduct
#print axioms exists_finiteAbelianDeligne
#print axioms mapFrobeniusPairing
#print axioms mapFrobeniusPairing_of_separable
#print axioms IsFrobeniusMonoidal.map_whiskerRight_whiskerLeft
#print axioms IsFrobeniusMonoidal.map_whiskerLeft_whiskerRight
#print axioms isIso_of_pairing_maps
#print axioms isIso_app_of_pairing
#print axioms isIso_of_monoidal_comonoidal
#print axioms BimoduleTensor.isSeparableFrobenius
#print axioms FiberEnd.Weak.isWeakBialgebra
#print axioms FiberEnd.Weak.isWeakAntipode
#print axioms BimoduleTensor.weakHopf_of_system
#print axioms BimoduleTensor.reconstruction
#print axioms FiberEnd.quasiReconstruction_of_quasiFiber
#print axioms FiberEnd.reconstructedQuasiAntipode
#print axioms QuasiFiberTensorCategory.end_isQuasiHopf
#print axioms QuasiFiberTensorCategory.classification
#print axioms QuantumDouble.multiplicationEquiv
#print axioms QuantumDouble.multiplicationEquiv_tmul
#print axioms QuantumDouble.finrank_presented
#print axioms QuantumDouble.doubleEquiv
#print axioms QuantumDouble.presentedR_eq_sum
#print axioms QuantumDouble.presentedQuasitriangular
#print axioms QuantumDouble.center_fiberEquivalent
#print axioms QuasiBialgebra.monoidalCategory
#print axioms QuasiBialgebra.GaugeEquiv.quasiFiberEquivalent
#print axioms QuasiAntipode.exactPairing
#print axioms QuasiAntipode.rigidCategory
#print axioms QuasiAntipode.isTensorCategory
#print axioms QuasiAntipode.pullback
#print axioms QuasiBialgebra.quasiAntipodeOfRightRigid
#print axioms QuasiBialgebra.isQuasiHopf_iff_rightRigid
#print axioms QuasiBialgebra.isQuasiHopf_iff_rigid
#print axioms QuasiAntipode.bijective
#print axioms QuasiBialgebra.Embedding.exists_free_basis
#print axioms free_of_injective_bialgHom
#print axioms finrank_dvd_of_injective_bialgHom_of_field
#print axioms IntegralPairing.larson_radford
#print axioms IntegralPairing.antipode_sq_eq_one
#print axioms IntegralPairing.antipode_sq_of_cosemisimple
#print axioms IntegralPairing.semisimple_pair_of_involutive
#print axioms IntegralPairing.cosemisimple_iff_involutive
#print axioms IntegralPairing.cosemisimple_iff_semisimple_representations

-- Nichols–Zoeller freeness over arbitrary fields.
#print axioms HasFiniteLength.cancel_copies
#print axioms FiniteModuleRep.cancel_copies
#print axioms FiniteScalarDescent.copies
#print axioms FiniteModuleRep.noether_deuring
#print axioms FiniteModuleRep.descend_basis
#print axioms exists_basis_of_injective_bialgHom
#print axioms free_of_injective_bialgHom_of_field
#print axioms exists_right_basis_of_injective_bialgHom
#print axioms free_right_of_injective_bialgHom

-- Relative Hopf modules of arbitrary dimension.
#print axioms RightCoaction.shear
#print axioms RelativeHopfModule.Compatible
#print axioms FiniteModuleRep.free_of_copies
#print axioms RelativeHopfModule.power_equiv
#print axioms RelativeHopfModule.free_finite
#print axioms LeftCoaction.restrict
#print axioms LeftCoaction.descend
#print axioms free_of_stable_quotients
#print axioms RelativeHopfModule.exists_finite_stable
#print axioms RelativeHopfModule.free
