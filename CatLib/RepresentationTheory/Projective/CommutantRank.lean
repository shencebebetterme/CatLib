/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:18:10 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.DegreeDivisibility

/-! # Commutants of modules over simple algebras

The commutant acts on the multiplicity space of the unique simple module.
The resulting dimension identity is used in Clifford theory for twisted
group algebras.
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveRep

open Module

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {k A M : Type*} [Field k] [Ring A] [Algebra k A] [AddCommGroup M] [Module k M]

/-- The algebra of operators commuting with a family of operators. -/
abbrev commutant {ι : Type*} (R : ι → End k M) :=
  Subalgebra.centralizer k (Set.range R)

theorem mem_commutant {ι : Type*} {R : ι → End k M} {f : End k M} :
    f ∈ commutant R ↔ ∀ i m, R i (f m) = f (R i m) := by
  rw [commutant, Subalgebra.mem_centralizer_iff]
  constructor
  · exact fun h i m => LinearMap.congr_fun (h _ (Set.mem_range_self i)) m
  · rintro h _ ⟨i, rfl⟩
    exact LinearMap.ext (h i)

/-- Commuting with a spanning collection of operators is equivalent to
linearity for the entire algebra. -/
def commutantEquivEnd {ι : Type*} (b : Basis ι k A) (α : A →ₐ[k] End k M) :
    letI := Module.compHom M α.toRingHom
    letI : IsScalarTower k A M := IsScalarTower.of_algebraMap_smul fun a x => by
      change α (algebraMap k A a) x = a • x
      rw [α.commutes]
      rfl
    commutant (fun i => α (b i)) ≃ₐ[k] End A M := by
  letI := Module.compHom M α.toRingHom
  letI : IsScalarTower k A M := IsScalarTower.of_algebraMap_smul fun a x => by
    change α (algebraMap k A a) x = a • x
    rw [α.commutes]
    rfl
  refine
    { toFun := fun f =>
        { toFun := f.val
          map_add' := map_add f.val
          map_smul' := fun a x => ?_ }
      invFun := fun f => ⟨f.restrictScalars k, mem_commutant.mpr fun i x => ?_⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  · have h : a ∈ Submodule.span k (Set.range b) := b.span_eq.symm ▸ Submodule.mem_top
    change f.val (α a x) = α a (f.val x)
    induction h using Submodule.span_induction with
    | mem a h =>
      obtain ⟨i, rfl⟩ := h
      exact (mem_commutant.mp f.property i x).symm
    | add a b _ _ ha hb => simp [map_add, ha, hb]
    | zero => simp
    | smul c a _ ha => simp [map_smul, ha]
  · exact (map_smul f (b i) x).symm

variable [IsAlgClosed k] [FiniteDimensional k A] [IsSimpleRing A]
  [FiniteDimensional k M] [Nontrivial M]

/-- The commutant is a full matrix algebra on the multiplicity space.
Its dimension times the original algebra dimension equals the square of
the module dimension. -/
theorem commutant_rank {ι : Type*} (b : Basis ι k A) (α : A →ₐ[k] End k M) :
    IsSimpleRing (commutant (fun i => α (b i))) ∧
    finrank k A * finrank k (commutant (fun i => α (b i))) = finrank k M * finrank k M := by
  let := Module.compHom M α.toRingHom
  let : IsScalarTower k A M := IsScalarTower.of_algebraMap_smul fun a x => by
    change α (algebraMap k A a) x = a • x
    rw [α.commutes]
    rfl
  let := IsArtinianRing.of_finite k A
  let := Module.Finite.of_restrictScalars_finite k A M
  obtain ⟨n, _, S, hs, ⟨e⟩⟩ := (IsSimpleRing.isIsotypic A M).linearEquiv_fun
  let : Nontrivial S := IsSimpleModule.nontrivial A S
  let : FiniteDimensional k S := inferInstanceAs (FiniteDimensional k (S.restrictScalars k))
  let β : A →ₐ[k] End k S := Algebra.lsmul k k S
  have hβ : Function.Bijective β := ⟨RingHom.injective β.toRingHom, simple_lsmul_surjective k A S⟩
  have d : finrank k A = finrank k S * finrank k S := by
    rw [(AlgEquiv.ofBijective β hβ).toLinearEquiv.finrank_eq, finrank_linearMap]
  let c : k ≃ₐ[k] End A S := AlgEquiv.ofBijective (Algebra.ofId k (End A S))
    (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k)
  let F : commutant (fun i => α (b i)) ≃ₐ[k] Matrix (Fin n) (Fin n) k :=
    (commutantEquivEnd b α).trans ((e.conjAlgEquiv k).trans
      ((endVecAlgEquivMatrixEnd ..).trans (.mapMatrix c.symm)))
  refine ⟨IsSimpleRing.of_ringEquiv F.symm.toRingEquiv inferInstance, ?_⟩
  rw [d, F.toLinearEquiv.finrank_eq, (e.restrictScalars k).finrank_eq,
    finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  simp only [finrank_matrix, Fintype.card_fin, finrank_self, mul_one]
  ac_rfl

end CatLib.ProjectiveRep
