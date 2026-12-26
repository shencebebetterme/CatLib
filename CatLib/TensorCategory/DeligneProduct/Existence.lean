/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import CatLib.Models.GradedVec.Finite.SmallModel
public import CatLib.Modular.MuegerCriterion
public import CatLib.TensorCategory.RegularSemisimple
public import CatLib.TensorCategory.Split.Rigid
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Idempotents.Biproducts
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Monoidal.Braided.Transport
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map

@[expose] public section
open CatLib
/-! # Existence of Deligne products of ribbon fusion categories -/

open CategoryTheory MonoidalCategory Limits ExactPairing Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace CatLib.FusionCategory

universe u v w v₁ v₂ u₁ u₂

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [BraidedCategory C]
  [RibbonStructure C] [IsFusionCategory k C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [RigidCategory D] [BraidedCategory D]
  [RibbonStructure D] [IsFusionCategory k D]

/-- A fusion category over an algebraically closed field is split by finitely many members, one of
them isomorphic to the unit. -/
theorem IsFusionCategory.exists_fin_splittingFamily (k : Type w) [Field k] [IsAlgClosed k]
    (C : Type u₁) [Category.{v₁} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [IsFusionCategory k C] :
    ∃ (n : ℕ) (s : Fin n → C) (i : Fin n), IsSplittingFamily k s ∧ Nonempty (s i ≅ 𝟙_ C) := by
  have : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
  have := RingCategory.simpleUnit k (C := C)
  have := IsMultifusionCategory.schur k (C := C)
  have h := isSplittingFamily_simpleRep k (C := C)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (SimpleClass C)
  obtain ⟨i⟩ := SimpleClass.rep_iso (𝟙_ C)
  refine ⟨n, fun a => (e.symm a).rep, e (SimpleClass.of (𝟙_ C)), ?_, ⟨?_⟩⟩
  · exact
      { eq_zero := fun a b hab => h.eq_zero _ _ (e.symm.injective.ne hab)
        exists_smul := fun a => h.exists_smul _
        id_ne_zero := fun a => h.id_ne_zero _
        id_mem_span := fun X => by
          refine Submodule.span_mono ?_ (h.id_mem_span X)
          rintro f ⟨x, p, q, rfl⟩
          obtain ⟨a, rfl⟩ := e.symm.surjective x
          exact ⟨a, p, q, rfl⟩ }
  · exact eqToIso (congrArg SimpleClass.rep (e.symm_apply_apply _)) ≪≫ i

end CatLib.FusionCategory

end
