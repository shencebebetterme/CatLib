/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 13:45:06 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.EssentialImage
public import CatLib.HopfAlgebra.Quantum.HighestWeight.SimpleClasses

/-! # Full embeddings into ordinary type-one representations

The ordinary highest-weight decomposition gives semisimplicity of the
source of a fully faithful additive functor. To obtain an equivalence it
then suffices to lift the dominant highest-weight objects.
-/

@[expose] public section
namespace CatLib.QuantumGroup.FiniteTypeOne
open CategoryTheory CategoryTheory.Limits
attribute [local instance] Abelian.hasFiniteBiproducts

universe u
variable {k I : Type u} [Field k] [Fintype I] [IsAlgClosed k] {D : Datum k I}
  (hq : ¬ IsOfFinOrder D.q) (hD : D.IsFiniteType) (h₂ : (2 : k) ≠ 0)
  {C : Type*} [Category* C] [Abelian C] (F : C ⥤ FiniteTypeOne D) [F.Additive]

section Embedding
variable [F.Full] [F.Faithful]
include hq hD h₂ F

/-- Full embeddings into the ordinary type-one category preserve simples. -/
theorem simple_obj_of_full (X : C) [Simple X] : Simple (F.obj X) :=
  ((hasSimpleBiproducts hq hD h₂).decompose _).simple_obj_of_full F

/-- Each object splits into the lifts of the ordinary simple summands. -/
theorem semisimple_of_full (X : C) : IsFiniteSemisimple X := by
  let := abelian D hq
  exact (semisimple hq hD h₂ (F.obj X)).of_fullyFaithful F

theorem isSemisimpleCategory_of_full : IsSemisimpleCategory C := by
  have := HasSchurDecomposition.ofAbelian (semisimple_of_full hq hD h₂ F)
  exact {}

/-- The decomposition in terms of the given zero morphisms. -/
theorem hasSimpleBiproducts_of_full : HasSimpleBiproducts C := by
  have := isSemisimpleCategory_of_full hq hD h₂ F
  infer_instance

end Embedding

include h₂ in
/-- Lifting all dominant highest-weight objects implies essential surjectivity. -/
theorem essSurj_of_highestObject
    (lifts : ∀ x, F.essImage (highestObject hq hD x)) : F.EssSurj := by
  let := abelian D hq
  refine essSurj_of_simple_lifts F (semisimple hq hD h₂) fun Y hY => ?_
  obtain ⟨x, ⟨e⟩⟩ := exists_highestObject_iso hq hD h₂ Y
  exact ⟨(lifts x).witness, ⟨(lifts x).getIso ≪≫ e⟩⟩

end CatLib.QuantumGroup.FiniteTypeOne
