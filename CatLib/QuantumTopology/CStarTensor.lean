/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 19:26:20 +08:00
-/
module

public import CatLib.QuantumTopology.Unitary
public import CatLib.FusionCategory.Unitarity.Polar.Semisimple
public import Canon.TensorCat.Unitary.CStarTensor.Additional
public import Canon.TensorCat.UnitaryEquivalence
import Canon.Lemmas.TensorCat.Unitarise.SemisimpleCStarBridge
import Canon.Lemmas.TensorCat.Unitarise.Polar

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

theorem isCStarFusion [UnitaryFusionCategory C] :
    letI := isFusion ℂ C
    letI := tensorDagger C
    TensorCat.IsCStarFusion C :=
  letI := isFusion ℂ C
  letI := tensorDagger C
  { isUnitaryFusion C with cstarPositive := fun ⦃_ _⦄ f => CStarCategory.comp_dagger_positive f }

theorem isCStarTensor [Preadditive C] [Linear ℂ C] [CStarCategory C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [UnitaryMonoidalCategory C] :
    letI := tensorDagger C
    TensorCat.IsCStarTensorCategory C :=
  letI := tensorDagger C
  { isCStar C with
    monoidalPreadditive := inferInstance
    monoidalLinear := inferInstance
    dagger_tensorHom := UnitaryMonoidalCategory.tensor_dagger
    dagger_associator := UnitaryMonoidalCategory.associator_unitary
    dagger_leftUnitor := UnitaryMonoidalCategory.leftUnitor_unitary
    dagger_rightUnitor := UnitaryMonoidalCategory.rightUnitor_unitary }

theorem semisimpleCStar [Abelian C] [Linear ℂ C] [CStarCategory C] [LocallyFinite ℂ C]
    (ss : ∀ X : C, IsFiniteSemisimple X) :
    letI := tensorDagger C
    TensorCat.IsSemisimpleCStarCategory C := by
  let := tensorDagger C
  let := locallyFinite (C := C) ℂ
  let : TensorCat.IsSemisimple C := ⟨fun X => (semisimple_iff C X).mpr (ss X)⟩
  let : TensorCat.IsCStarCat C :=
    ⟨fun f => (CStarCategory.dagger_comp_eq_zero_iff f).mp,
      fun ⦃_ _⦄ f => CStarCategory.comp_dagger_positive f⟩
  exact TensorCat.IsSemisimpleCStarCategory.of_isCStarCat C

end FromCatLib

section ToCatLib
variable [Preadditive C] [Linear ℂ C] [TensorCat.DaggerCategory C]

theorem semisimpleDagger [TensorCat.IsSemisimpleCStarCategory C] :
    CStarCategory.SemisimpleDagger C := by
  let := TensorCat.IsSemisimpleCStarCategory.hasFiniteBiproducts (C := C)
  apply Unitary.semisimple_of_sums
  intro X
  obtain ⟨n,S,b,t,⟨hb⟩,⟨e⟩⟩ :=
    TensorCat.IsSemisimpleCStarCategory.exists_simples_biproduct X
  refine ⟨n,S,fun i f => ?_,⟨e ≪≫ biproduct.uniqueUpToIso _ hb⟩⟩
  obtain ⟨z,h⟩ := (t i).surjective (End.of f)
  rw [Algebra.algebraMap_eq_smul_one] at h
  exact ⟨z,congrArg End.asHom h.symm⟩

theorem unitaryMonoidal [MonoidalCategory C] [TensorCat.IsCStarTensorCategory C] :
    letI := underlyingDagger C
    UnitaryMonoidalCategory C :=
  letI := underlyingDagger C
  ⟨TensorCat.IsCStarTensorCategory.dagger_tensorHom, TensorCat.IsCStarTensorCategory.dagger_associator,
    TensorCat.IsCStarTensorCategory.dagger_leftUnitor, TensorCat.IsCStarTensorCategory.dagger_rightUnitor⟩

end ToCatLib

section Functor

variable {C} {D : Type*} [Category* D] [Preadditive C] [Linear ℂ C] [CStarCategory C]
    [Preadditive D] [Linear ℂ D] [CStarCategory D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal]

theorem unitaryFunctor_iff :
    letI := tensorDagger C
    letI := tensorDagger D
    TensorCat.IsUnitaryMonoidalFunctor F ↔ Unitary.IsUnitary F :=
  ⟨fun h => ⟨fun f => h.1 f,h.2.2,h.2.1⟩, fun h => ⟨fun ⦃_ _⦄ f => h.map f,h.tensor,h.unit⟩⟩

/-- Unitary essential surjectivity on the target. -/
theorem unitaryEquivalence_iff :
    letI := tensorDagger C
    letI := tensorDagger D
    TensorCat.IsUnitaryMonoidalEquivalence F ↔
      F.Additive ∧ F.Linear ℂ ∧ F.IsEquivalence ∧ Unitary.IsUnitary F ∧
        Unitary.UnitaryEssSurj F := by
  let := tensorDagger C
  let := tensorDagger D
  constructor
  · rintro ⟨⟨a,l⟩,⟨full,faith⟩,u,s⟩
    let : F.EssSurj := ⟨fun Y => by obtain ⟨X,i,_⟩ := s Y; exact ⟨X,⟨i⟩⟩⟩
    exact ⟨a,l,{},(unitaryFunctor_iff F).mp u,s⟩
  · rintro ⟨a,l,e,u,s⟩
    exact ⟨⟨a,l⟩,⟨inferInstance,inferInstance⟩,(unitaryFunctor_iff F).mpr u,s⟩

theorem unitaryEquivalence_of_equivalence [F.Additive] [F.Linear ℂ] [F.IsEquivalence]
    (h : Unitary.IsUnitary F) :
    letI := tensorDagger C
    letI := tensorDagger D
    TensorCat.IsUnitaryMonoidalEquivalence F := by
  exact (unitaryEquivalence_iff F).mpr
    ⟨inferInstance,inferInstance,inferInstance,h,Unitary.unitaryEssSurj F⟩

end Functor
end CatLib.QuantumTopology
