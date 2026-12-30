/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:33:38 +08:00
-/
module

public import CatLib.TwoCategory.Suspension.ModHoms

/-! # Modules as the idempotent completion of a delooping

For a multifusion category the bimodule pseudofunctor out of its
delooping's idempotent completion is a biequivalence by Ostrik's theorem
and Eilenberg–Watts. Its object assignment is literally the category of
left modules. Its value on a 1-cell is tensoring with the given bimodule.
The projection identity specifies the action on 2-cells.

See Douglas–Reutter, Proposition 1.3.13. Adapted from quantum-topology
4934c65, R1411, copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
open CategoryTheory Bicategory Limits MonoidalCategory CatLib CatLib.TwoCategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory.SeparableMonad
universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (A : Type u) [Category.{v} A]
  [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  [AdmitsMultifusion k A]

/-- Tensoring with bimodules gives the canonical biequivalence. -/
theorem leftModPseudofunctor_isBiequivalence [IsIdempotentComplete A] [HasCoequalizers A]
    [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)] :
    IsBiequivalence (leftModPseudofunctor k A) where
  onHom := leftModPseudofunctor_mapFunctor_isEquivalence k
  onObjects := exists_leftModObj_equivalence k

/-- The canonical comparison admits a quasi-inverse, with equivalences of
pseudofunctors on both sides. The formula on 2-cells determines them after
precomposition with each coequalizer projection. -/
theorem delooping_module_equivalence :
    haveI := AdmitsLocallyFinite.isIdempotentComplete k A
    haveI := AdmitsMultitensor.hasCoequalizers k A
    haveI := AdmitsMultitensor.preservesColimits_tensorLeft k (C := A)
    haveI := AdmitsMultitensor.preservesColimits_tensorRight k (C := A)
    let F := leftModPseudofunctor k A
    (∃ G : SemisimpleModuleCat.{v, max u v} k A ⥤ᵖ SeparableMonad (MonoidalDelooping A),
      Nonempty (Bicategory.Equivalence (Pseudofunctor.id _) (G.comp F)) ∧
      Nonempty (Bicategory.Equivalence (Pseudofunctor.id _) (F.comp G))) ∧
    ∀ {P Q : SeparableMonad (MonoidalDelooping A)} {M N : P ⟶ Q} (η : M ⟶ N)
      (X : Mod A P.algebra.X),
      (tensorData M).π X ≫ ((RightModuleFunctor.natTrans (F.map₂ η)).app X).hom =
        (bimodHom η).hom ▷ X.X ≫ (tensorData N).π X := by
  have := AdmitsLocallyFinite.isIdempotentComplete k A
  have := AdmitsMultitensor.hasCoequalizers k A
  have := AdmitsMultitensor.preservesColimits_tensorLeft k (C := A)
  have := AdmitsMultitensor.preservesColimits_tensorRight k (C := A)
  intro F
  exact ⟨(leftModPseudofunctor_isBiequivalence k A).exists_quasiInverse, π_leftModMap₂ k⟩

end CategoryTheory.Bicategory.SeparableMonad
