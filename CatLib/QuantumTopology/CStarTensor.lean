/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 19:26:20 +08:00
-/
module

public import CatLib.QuantumTopology.Unitary
public import CatLib.FusionCategory.Unitarity.Polar.Semisimple
public import CatLib.FusionCategory.Unitarity.Linear.CStarTensor.Properties
public import CatLib.TensorCategory.UnitaryEquivalence
import CatLib.FusionCategory.Unitarity.Lifting.SemisimpleCStarBridge
import CatLib.FusionCategory.Unitarity.Lifting.Polar

/-! # Semisimple C*-tensor categories and unitary equivalences

The unitary lift of an equivalence may be required to be essentially
surjective by unitary isomorphisms. There is no finiteness assumption
on the set of simple classes in this comparison.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumTopology
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

variable (C : Type*) [Category* C]
section FromCatLib

theorem isCStarTensor [Preadditive C] [Linear ℂ C] [CStarCategory C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [UnitaryMonoidalCategory C] :
    CatLib.TensorCategory.IsCStarTensorCategory C :=
  { toAdmitsCStarNorm := inferInstance
    toUnitaryMonoidalCategory := inferInstance
    monoidalPreadditive := inferInstance
    monoidalLinear := inferInstance }

theorem semisimpleCStar [Abelian C] [Linear ℂ C] [CStarCategory C] [LocallyFinite ℂ C]
    (ss : ∀ X : C, IsFiniteSemisimple X) :
    CatLib.TensorCategory.IsSemisimpleCStarCategory C := by
  let := AdmitsLocallyFinite.ofExisting (C := C) ℂ
  let : CatLib.HasSimpleBiproducts C := ⟨fun X => (hasSimpleBiproduct_iff X).mpr (ss X)⟩
  exact CatLib.TensorCategory.IsSemisimpleCStarCategory.of_isCStarCat C

end FromCatLib

section ToCatLib
variable [Preadditive C] [Linear ℂ C] [CatLib.DaggerCategory C] [DaggerLinear C]

theorem semisimpleDagger [CatLib.TensorCategory.IsSemisimpleCStarCategory C] :
    CStarCategory.SemisimpleDagger C := by
  let := CatLib.TensorCategory.IsSemisimpleCStarCategory.hasFiniteBiproducts (C := C)
  apply Unitary.semisimple_of_sums
  intro X
  obtain ⟨n,S,b,t,⟨hb⟩,⟨e⟩⟩ :=
    CatLib.TensorCategory.IsSemisimpleCStarCategory.exists_simples_biproduct X
  refine ⟨n,S,fun i f => ?_,⟨e ≪≫ biproduct.uniqueUpToIso _ hb⟩⟩
  obtain ⟨z,h⟩ := (t i).surjective (End.of f)
  rw [Algebra.algebraMap_eq_smul_one] at h
  exact ⟨z,congrArg End.asHom h.symm⟩

end ToCatLib

section Functor

variable {C} {D : Type*} [Category* D] [Preadditive C] [Linear ℂ C] [CStarCategory C]
    [Preadditive D] [Linear ℂ D] [CStarCategory D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal]

theorem unitaryEquivalence_of_equivalence [F.Additive] [F.Linear ℂ] [F.IsEquivalence]
    (h : Unitary.IsUnitary F) :
    CatLib.TensorCategory.IsUnitaryMonoidalEquivalence F :=
  ⟨inferInstance,inferInstance,inferInstance,h,Unitary.unitaryEssSurj F⟩

end Functor
end CatLib.QuantumTopology
