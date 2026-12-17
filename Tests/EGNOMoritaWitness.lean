/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:18:56 +08:00
-/
import CatLib.TensorCategory.Module.MoritaWitness

/-! Regression tests for EGNO 7.12.17–18 over any field. -/

open CategoryTheory MonoidalCategory MonoidalOpposite CatLib
universe u v u' v' uM vM w

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [FiniteTensorCategory k C]
  {D : Type u'} [Category.{v'} D] [TensorCategory k D]

section
variable {M : Type uM} [Category.{vM} M] [Abelian M] [Linear k M]
  [MonoidalLeftAction C M] [LinearModuleCategory C M k]
  (e : MoritaDualEquivalence (C := C) (D := D) k M)

example : e.reverseEquivalence.functor.Monoidal := inferInstance
example : e.reverseEquivalence.functor.Additive := inferInstance
example : e.reverseEquivalence.functor.Linear k := inferInstance

include e in
example : Nonempty (k ≃ₐ[k] End (ModuleFunctor.id C M)) := ⟨e.identityEndEquiv⟩

include e in
example (h : IsExactModuleAction C M) :
    FiniteAbelianCategory k M ∧ IsFaithfulModuleCategory C M ∧
    IsIndecomposableModuleCategory k C M :=
  ⟨e.finiteAbelian_of_finiteTensor h, e.faithful, e.indecomposable_of_finiteTensor h⟩

end

example (h : AreCategoricallyMoritaEquivalent.{uM,vM} k C D) :
    ∃ (M : Type uM) (_ : Category.{vM} M) (_ : Abelian M) (_ : Linear k M)
      (_ : MonoidalLeftAction C M),
      LinearModuleCategory C M k ∧ FiniteAbelianCategory k M ∧ IsExactModuleAction C M ∧
      IsFaithfulModuleCategory C M ∧
      ∃ t : D ≌ (DualModuleCategory C M k)ᴹᵒᵖ, Nonempty t.functor.Monoidal := by
  obtain ⟨M, c, a, l, act, lin, fin, ex, faith, ⟨e⟩⟩ := h.exists_finite_faithful
  exact ⟨M, c, a, l, act, lin, fin, ex, faith, e.reverseEquivalence, ⟨inferInstance⟩⟩

#print axioms CatLib.MoritaDualEquivalence.reverseEquivalence
#print axioms CatLib.MoritaDualEquivalence.reverseEquivalence_monoidal
#print axioms CatLib.MoritaDualEquivalence.reverseEquivalence_linear
#print axioms CatLib.MoritaDualEquivalence.identityEndEquiv
#print axioms CatLib.MoritaDualEquivalence.faithful
#print axioms CatLib.MoritaDualEquivalence.subsingleton_orbit
#print axioms CatLib.MoritaDualEquivalence.indecomposable_of_finiteTensor
#print axioms CatLib.MoritaDualEquivalence.finiteAbelian_of_finiteTensor
#print axioms CatLib.AreCategoricallyMoritaEquivalent.exists_finite_faithful
