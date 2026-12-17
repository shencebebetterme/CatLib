/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:15:25 +08:00
-/
module

public import CatLib.TwoCategory.Gray.EckmannHilton
public import CatLib.TwoCategory.Generator
public import CatLib.TensorCategory.Semisimple.SimpleTensorUnit

/-! # The braided fusion category of loops on a simple unit

Only the two unital restrictions of the tensor pseudofunctor are used
for the braiding. The fusion result needs adjoints and local finite
semisimplicity. In the connected case the unit also generates.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory

variable {B : Type*} [Bicategory B] [∀ X Y : B, Abelian (X ⟶ Y)]
    (k : Type*) [Field k] [∀ X Y : B, Linear k (X ⟶ Y)]

section Local
variable [LocallyFiniteSemisimple k B] [HasAdjoints B]

/-- Over a splitting field, simplicity of `X` is equivalent to the fusion
property for the given monoidal category of its loops. -/
theorem simple_iff_end_fusion (X : B) (s : IsSplit k (X ⟶ X)) :
    letI := endRigid X
    SimpleObject X ↔ IsFusionCategory k (X ⟶ X) := by
  let := endRigid X
  refine ⟨fun h => end_isFusion_of_split k X s, fun h => ?_⟩
  let := FusionCategory.ofExisting k (X ⟶ X)
  exact RingCategory.simpleUnit k (C := X ⟶ X)

/-- The categorical Eckmann–Hilton theorem with finiteness.
The tensor product is horizontal composition and its braiding is the
actual crossing coming from the tensor pseudofunctor. -/
theorem omega_braided_fusion [IsAlgClosed k] {I : B} [SimpleObject I]
    (T : Gray.UnitTensor B I) :
    letI := endRigid I
    IsFusionCategory k (EndMonoidal I) ∧
      ∃ b : BraidedCategory (EndMonoidal I), ∀ f g, b.braiding f g = T.crossing f g :=
  ⟨end_isFusion k I, T.braided, fun f g => T.braiding_eq f g⟩

end Local

/-- In the connected case the same object that supports the braided
fusion category generates under finite sums and condensation. -/
theorem connected_unit [IsAlgClosed k] [FiniteSemisimple k B] {I : B} [SimpleObject I]
    (T : Gray.UnitTensor B I) (h : Connected B) :
    letI := endRigid I
    Generates I ∧ IsFusionCategory k (EndMonoidal I) ∧
      ∃ b : BraidedCategory (EndMonoidal I), ∀ f g, b.braiding f g = T.crossing f g :=
  ⟨simple_generates k h I, omega_braided_fusion k T⟩

end CatLib.TwoCategory
