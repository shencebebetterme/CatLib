/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 13:55:28 +08:00
-/
module

public import CatLib.HopfAlgebra.Indicators.IntegralPair
public import CatLib.HopfAlgebra.QuasiRep.Unimodular
public import CatLib.FusionCategory.Integrals.CosemisimpleUnimodular

/-! # Cosemisimple unimodular Hopf algebras -/

@[expose] public section
noncomputable section
namespace CatLib.HopfIndicator
open CategoryTheory MonoidalCategory FiniteModuleRep FusionCenter FusionCenter.Integrals
open Module Coalgebra WithConv IntegralPairing
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid repFiniteTensor
local notation "R" => FiniteModuleRep k H
local notation "D" => WithConv (Dual k H)

theorem cosemisimple_test {f : WithConv (H →ₗ[k] k)}
    (hf : f ∈ leftIntegrals (dualCounit k H)) (ne : f ≠ 0) :
    IsCosemisimpleCoalgebra k H ↔ f.ofConv 1 ≠ 0 := by
  let := QuantumDouble.dualCopHopfAlgebra k H
  let : FiniteDimensional k (D) := Module.Finite.equiv (WithConv.linearEquiv k (Dual k H)).symm
  let : IsArtinianRing (D) := IsArtinianRing.of_finite k (D)
  rw [cosemisimple_iff_jacobson_eq_bot,← IsArtinianRing.isSemisimpleRing_iff_jacobson]
  exact (QuasiBialgebra.ofBialgebra_isQuasiHopf k (D)).semisimple_iff_counit_ne_zero hf ne

variable [IsAlgClosed k]

theorem unimodular_iff :
    IsUnimodularCategory (R) ↔ HasCoincidentIntegrals (Bialgebra.counitAlgHom k H) :=
  (QuasiAntipode.ofHopfAlgebra k H).isUnimodularCategory_iff
    (QuasiAntipode.ofHopfAlgebra_bijective k H (finite_antipode_bijective k H))

variable {I : FiniteModuleRep k H ⥤ Center (FiniteModuleRep k H)}
    (a : Center.forget _ ⊣ I)
local notation "η" => a.unit.app (𝟙_ (Center (FiniteModuleRep k H)))
local notation "d" => LinearEquiv.refl k k

omit [IsAlgClosed k] in
theorem coord_unit :
    coord k H a (𝟙_ _) (d) ((η).f.hom.hom (1 : k)) = 1 := by
  unfold coord
  refine (symbol_nat k H (𝟙_ _) (I.obj (𝟙_ _))
    ((d).toLinearMap ∘ₗ (a.counit.app (𝟙_ _)).hom.hom) (η) (1 : k)).trans ?_
  have h : ((d).toLinearMap ∘ₗ (a.counit.app (𝟙_ _)).hom.hom) ∘ₗ
      (η).f.hom.hom = LinearMap.id :=
    congrArg (fun f => (FiniteModuleRep.Hom.hom f).hom) (a.left_triangle_components (𝟙_ (Center (R))))
  rw [h,symbol_unit,one_smul]

theorem cu_scalar (v : Normalization k a (𝟙_ _)) :
    (η).f ≫ v.functional.f ≠ 0 ↔ (functional k H a (𝟙_ _) (d) v).ofConv 1 ≠ 0 := by
  rw [← coord_unit k H a, functional_coord]
  apply not_congr
  constructor
  · intro h
    exact congrArg (fun f => (FiniteModuleRep.Hom.hom f).hom (1 : k)) h
  · intro h
    apply hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change v.functional.f.hom.hom ((η).f.hom.hom x) = (0 : k)
    have e (y : k) : v.functional.f.hom.hom ((η).f.hom.hom y) = (0 : k) := by
      rw [← mul_one y,← smul_eq_mul, map_smul,map_smul,h,smul_zero]
    exact e x

/-- Shimizu Theorem 4.14. -/
theorem cu_rep :
    CU k a ↔ IsCosemisimpleCoalgebra k H ∧ HasCoincidentIntegrals (Bialgebra.counitAlgHom k H) := by
  rw [← unimodular_iff]
  by_cases h : IsUnimodularCategory (R)
  · obtain ⟨v⟩ := exists_normalization k a h
    have ne : functional k H a (𝟙_ _) (d) v ≠ 0 := by
      intro eq
      have t := normalized k H a (𝟙_ _) (d) v
      simp [eq] at t
    rw [cu_test k a h v,cu_scalar,cosemisimple_test k H (coinvariant k H a (𝟙_ _) (d) v) ne,
      and_iff_left h]
  · exact iff_of_false (fun g => h g.1) (fun g => h g.2)

theorem cu_lifting : UnitLifting (R) ↔
    IsCosemisimpleCoalgebra k H ∧ HasCoincidentIntegrals (Bialgebra.counitAlgHom k H) := by
  obtain ⟨I,a⟩ := CentralEnd.finiteAdjunction k (R)
  exact (cu_iff k a).symm.trans (cu_rep k H a)

/-- Corollary 4.15. -/
theorem cu_gauge {A : Type u} [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
    (F : FiniteModuleRep k H ⥤ FiniteModuleRep k A) [F.Monoidal] [F.IsEquivalence] :
    IsCosemisimpleCoalgebra k H ∧ HasCoincidentIntegrals (Bialgebra.counitAlgHom k H) ↔
    IsCosemisimpleCoalgebra k A ∧ HasCoincidentIntegrals (Bialgebra.counitAlgHom k A) :=
  (cu_lifting k H).symm.trans ((unitLifting_iff F).trans (cu_lifting k A))

end CatLib.HopfIndicator
