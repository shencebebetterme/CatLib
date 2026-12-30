/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The idempotent completion of a delooped multifusion category is equivalent to `Mod(A)`.
-/
public import CatLib.CategoryTheory.Bicategory.Whitehead
public import CatLib.TwoCategory.Biequivalence
public import CatLib.TensorCategory.Bimodule.TensorPseudofunctor
public import CatLib.TensorCategory.Module.SemisimpleCat.Equivalence
public import CatLib.FusionCategory.Ostrik.MultifusionRight

@[expose] public section
open CatLib
/-! # Tensoring with bimodules is an equivalence of bicategories -/

universe w v u

open CategoryTheory Limits MonoidalCategory MonoidalRightAction Functor.LaxRightLinear

namespace CategoryTheory.Bicategory.SeparableMonad

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {A : Type u} [Category.{v} A]
  [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  [CatLib.AdmitsMultifusion k A] [IsIdempotentComplete A] [HasCoequalizers A]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

omit [IsIdempotentComplete A] [HasCoequalizers A]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- Every finite semisimple right module category is equivalent to left modules over a separable
algebra. -/
theorem exists_leftModObj_equivalence (M : SemisimpleModuleCat.{v, max u v} k A) :
    ∃ P : SeparableMonad (MonoidalDelooping A), Nonempty (leftModObj k P ≌ M) := by
  obtain ⟨R, hR, F, hF, hadd, hlin, heq⟩ :=
    CatLib.TensorCategory.Ostrik.exists_isSeparableAlgebra_leftMod_equivalence k (A := A) (M := M.carrier)
  obtain ⟨P, rfl⟩ := exists_algebra_eq R hR
  let e := F.asEquivalence
  let _ : e.functor.RightLinear A := hF
  have hF' : e.functor.Linear k := ⟨fun f r => hlin f r⟩
  have : e.functor.Additive := hadd
  exact ⟨P, ⟨CatLib.TwoCategory.reverse
    (SemisimpleModuleCat.ofEquivalence (N := M) (M := leftModObj k P) e)⟩⟩

end CategoryTheory.Bicategory.SeparableMonad
