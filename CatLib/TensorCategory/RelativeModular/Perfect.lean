/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:42:10 +08:00
-/
module

public import CatLib.TensorCategory.RelativeModular.Formula
public import CatLib.CategoryTheory.Abelian.FiniteLeftAdjoint
public import CatLib.CategoryTheory.Abelian.FiniteOpposite
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.Tactic.TFAE

/-! # Perfect tensor functors and the adjunction tower -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeModular
open CategoryTheory MonoidalCategory Category Limits TensorFunctor
open Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D]
    {F : C ⥤ D} [F.Monoidal] [F.Additive] [F.Linear k]
    {L I : D ⥤ C} (l : L ⊣ F) (a : F ⊣ I)

omit [F.Monoidal] [F.Additive] [F.Linear k] in
include k in
theorem preserves_iff :
    F.PreservesProjectiveObjects ↔ F.PreservesInjectiveObjects := by
  let := regularLinearModuleCategory k (C := C)
  let := regularLinearModuleCategory k (C := D)
  have c := exactModule_projective_iff_injective k (regularExactModuleAction C)
  have d := exactModule_projective_iff_injective k (regularExactModuleAction D)
  exact ⟨fun h => ⟨fun {X} hx => (d _).mp (h.projective_obj ((c X).mpr hx))⟩,
    fun h => ⟨fun {X} hx => (d _).mpr (h.injective_obj ((c X).mp hx))⟩⟩

omit [F.Monoidal] [F.Linear k] in
include k l in
theorem left_exact_iff : PreservesFiniteLimits L ↔ F.PreservesProjectiveObjects := by
  let := l.isLeftAdjoint
  let := l.left_adjoint_additive
  let : EnoughInjectives C := ⟨fun X => by
    obtain ⟨J,i,h⟩ := FiniteAbelianCategory.exists_injective_hull k X
    exact ⟨J,h.injective,i,h.mono⟩⟩
  rw [preserves_iff k]
  constructor
  · intro h
    exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms l
  · intro h
    let := Functor.preservesMonomorphisms_of_adjunction_of_preservesInjectiveObjects l
    let := Functor.preservesHomology_of_preservesMonos_and_cokernels L
    exact Functor.preservesFiniteLimits_of_preservesHomology L

omit [F.Monoidal] [F.Linear k] in
include k a in
theorem right_exact_iff : PreservesFiniteColimits I ↔ F.PreservesProjectiveObjects := by
  let := a.isRightAdjoint
  let := a.right_adjoint_additive
  constructor
  · intro h
    exact Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms a
  · intro h
    let := Functor.preservesEpimorphisms_of_adjunction_of_preservesProjectiveObjects a
    let := Functor.preservesHomology_of_preservesEpis_and_kernels I
    exact Functor.preservesFiniteColimits_of_preservesHomology I

include l a in
/-- Lemma 4.3. Exactness of each adjoint is expressed by the half of
exactness that does not come for free from the adjunction. -/
theorem perfect :
    List.TFAE [L.IsRightAdjoint, I.IsLeftAdjoint, ∃ X, IsRelative L I X,
      PreservesFiniteLimits L, PreservesFiniteColimits I, F.PreservesProjectiveObjects] := by
  tfae_have 1 ↔ 4 := by
    constructor
    · intro h
      infer_instance
    · intro h
      let := l.left_adjoint_additive
      let := ModuleAdjunction.leftAdjoint_kLinear k l
      exact FiniteLeftAdjoint.isRightAdjoint k L
  tfae_have 2 ↔ 5 := by
    constructor
    · intro h
      infer_instance
    · intro h
      let := a.right_adjoint_additive
      let := ModuleAdjunction.rightAdjoint_kLinear k a
      exact FiniteRightAdjoint.isLeftAdjoint k I
  tfae_have 3 ↔ 2 := exists_iff l a
  tfae_have 4 ↔ 6 := left_exact_iff k l
  tfae_have 5 ↔ 6 := right_exact_iff k a
  tfae_finish

end CatLib.RelativeModular
