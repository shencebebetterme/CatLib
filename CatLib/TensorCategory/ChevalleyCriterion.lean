/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:38:26 +08:00
-/
module
public import CatLib.TensorCategory.Duality.Simplicity

public import CatLib.CategoryTheory.Semisimple.Closure
public import CatLib.CategoryTheory.Monoidal.Duality.BiproductDuality
public import CatLib.TensorCategory.Semisimple.SimpleTensorUnit

/-! # Testing the Chevalley property on simple objects (EGNO 4.12.7)

Duality preserves simplicity because it reverses short exact sequences and
detects zero objects. Thus only tensor products need to be tested on simples.
-/

@[expose] public section
namespace CatLib

open CategoryTheory Limits MonoidalCategory MonoidalPreadditive
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C : Type*} [Category* C] [Abelian C]

variable [MonoidalCategory C] [MonoidalPreadditive C]

/-- To prove closure under tensor products of finite sums of simples, it suffices
to test the products `X ⊗ Y` of simple objects. -/
theorem IsFiniteSemisimple.tensor {X Y : C}
    (hX : IsFiniteSemisimple X) (hY : IsFiniteSemisimple Y)
    (test : ∀ (A B : C), Simple A → Simple B → IsFiniteSemisimple (A ⊗ B)) :
    IsFiniteSemisimple (X ⊗ Y) := by
  obtain ⟨m, A, hA, ⟨e⟩⟩ := hX
  obtain ⟨n, B, hB, ⟨f⟩⟩ := hY
  apply IsFiniteSemisimple.of_iso _ (whiskerRightIso e Y ≪≫ rightDistributor A Y)
  refine IsFiniteSemisimple.biproduct _ fun i => ?_
  apply IsFiniteSemisimple.of_iso _ (whiskerLeftIso (A i) f ≪≫ leftDistributor (A i) B)
  exact IsFiniteSemisimple.biproduct _ fun j => test _ _ (hA i) (hB j)

variable (k : Type*) [Field k] [Linear k C]
include k

section
variable [MultiringCategory k C]
attribute [local instance 2000] RightRigidCategory.rightDual LeftRigidCategory.leftDual

/-- Both duals of a finite direct sum of simples are finite direct sums of simples. -/
theorem IsFiniteSemisimple.duals [RigidCategory C] {X : C} (h : IsFiniteSemisimple X) :
    IsFiniteSemisimple (ᘁX : C) ∧ IsFiniteSemisimple (Xᘁ : C) := by
  obtain ⟨n, V, hV, ⟨e⟩⟩ := h
  let l := hasLeftDualOfBiproduct V e
  let r := hasRightDualOfBiproduct V e
  refine ⟨⟨n, fun i => ᘁ(V i), ?_, ⟨leftDualIso (LeftRigidCategory.leftDual X).exact l.exact⟩⟩,
    ⟨n, fun i => (V i)ᘁ, ?_, ⟨rightDualIso (RightRigidCategory.rightDual X).exact r.exact⟩⟩⟩
  · intro i
    let := hV i
    exact simple_leftDual_of_simple k (V i)
  · intro i
    let := hV i
    exact simple_rightDual_of_simple k (V i)

end

variable [RigidCategory C] [IsTensorCategory k C]

/-- EGNO 4.12.7. Semisimplicity of products of simple objects implies the
Chevalley property over any field, without a finiteness hypothesis on the set of simples. -/
theorem hasChevalleyProperty_of_simple_tensor
    (test : ∀ (A B : C), Simple A → Simple B → IsFiniteSemisimple (A ⊗ B)) :
    HasChevalleyProperty (C := C) := by
  let := RingCategory.simpleUnit (C := C) k
  exact ⟨IsFiniteSemisimple.of_simple _, fun V => IsFiniteSemisimple.biproduct V,
    fun sub hY => hY.subquotient (LocallyFinite.finite_length (k := k)) sub,
    fun hX hY => hX.tensor hY test, fun hX => hX.duals k⟩

/-- The Chevalley property is equivalent to the test on pairs of simple objects. -/
theorem hasChevalleyProperty_iff_simple_tensor :
    HasChevalleyProperty (C := C) ↔
      ∀ (A B : C), Simple A → Simple B → IsFiniteSemisimple (A ⊗ B) :=
  ⟨fun h A B _ _ => h.tensor (IsFiniteSemisimple.of_simple A) (IsFiniteSemisimple.of_simple B),
    hasChevalleyProperty_of_simple_tensor k⟩

end CatLib
