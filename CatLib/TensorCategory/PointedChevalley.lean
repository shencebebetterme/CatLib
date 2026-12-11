module

public import CatLib.CategoryTheory.Semisimple.Closure
public import CatLib.CategoryTheory.Monoidal.Duality.BiproductDuality
public import CatLib.CategoryTheory.Monoidal.InvertibleClasses
public import CatLib.TensorCategory.Pointed
public import CatLib.TensorCategory.Semisimple.SimpleTensorUnit

/-! # The Chevalley property for pointed tensor categories (EGNO 4.12.4)

Tensor products and duals of invertible objects are invertible. Distributing
over finite sums gives the Chevalley property, even when extensions do not split.
-/

@[expose] public section
namespace CatLib

open CategoryTheory Limits MonoidalCategory MonoidalPreadditive
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C : Type*} [Category* C]

section
variable [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]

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

variable [RigidCategory C]

/-- A pointed tensor category satisfies the Chevalley property (EGNO 4.12.4).
The ambient abelian category need only be locally finite. -/
theorem IsPointedTensorCategory.hasChevalleyProperty (k : Type*) [Field k] [Linear k C]
    [IsTensorCategory k C] (h : IsPointedTensorCategory (C := C)) :
    HasChevalleyProperty (C := C) := by
  let := RingCategory.simpleUnit (C := C) k
  refine ⟨IsFiniteSemisimple.of_simple _, fun V => IsFiniteSemisimple.biproduct V,
    fun sub hY => hY.subquotient (LocallyFinite.finite_length (k := k)) sub, ?_, ?_⟩
  · intro X Y hX hY
    refine hX.tensor hY fun A B ha hb => ?_
    let := ((h A ha).tensor (h B hb)).simple
    exact IsFiniteSemisimple.of_simple _
  · rintro X ⟨n, V, hV, ⟨e⟩⟩
    let l := hasLeftDualOfBiproduct V e
    let r := hasRightDualOfBiproduct V e
    refine ⟨⟨n, fun i => ᘁ(V i), ?_, ⟨leftDualIso (LeftRigidCategory.leftDual X).exact l.exact⟩⟩,
      ⟨n, fun i => (V i)ᘁ, ?_, ⟨rightDualIso (RightRigidCategory.rightDual X).exact r.exact⟩⟩⟩
    · intro i
      have t := h _ (hV i)
      let := (t.dual ((V i)ᘁ)).simple
      exact Simple.of_iso (t.dualIso (ᘁ(V i)) ((V i)ᘁ))
    · exact fun i => ((h _ (hV i)).dual ((V i)ᘁ)).simple

end

/-- Bundled version of EGNO 4.12.4 for `PointedTensorCategory k C`. -/
theorem PointedTensorCategory.hasChevalleyProperty (k : Type*) [Field k]
    [c : PointedTensorCategory k C] : HasChevalleyProperty (C := C) :=
  c.pointed.hasChevalleyProperty k

end CatLib
