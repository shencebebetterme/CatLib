/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:20:03 +08:00
-/
module

public import CatLib.FusionCategory.Witt.ScalarExtension.Descent

/-!
# Super-Witt models over two fields

Use the algebraic coordinates of a braided category to realize a
slightly degenerate model over another algebraically closed field.
Its dimension and the tests for relative products survive this change.

Part of the super-Witt kernel theorem in quantum-topology 4934c65,
R0765, copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory MonoidalCategory ScalarExtension Semisimple DeligneTensorProduct
open scoped Classical TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts ScalarExtension.linear
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 200000

/-- A simultaneous realization along two embeddings of a fixed field. -/
structure Realization (K : Type) (M : Type*) {L : Type*} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] [IsAlgClosed L] [IsAlgClosed M]
    [CharZero L] [CharZero M] (X : Model L) where
  model : Model M
  compare : BraidedScalarComparison K L M X.C model.C
  dim : fusionGlobalFPDim (C := X.C) L = fusionGlobalFPDim (C := model.C) M

namespace Realization
variable {K L M : Type} [Field K] [Field L] [Field M] [IsAlgClosed L] [IsAlgClosed M]
    [CharZero L] [CharZero M]

local notation "A" => algebraicClosure ℚ L

theorem exists_algebraic [Algebra (A) M] (X : Model L) : Nonempty (Realization (A) M X) := by
  obtain ⟨B,c,b,a,h⟩ := BraidedBaseChange.exists_descent (RingEquiv.refl (A)) X.C
  obtain ⟨s⟩ := a.commonSymm.slight X.base
  let d := SchurGenerators.ofFullyFaithful (A) (𝟭 B) (Functor.FullyFaithful.id _)
    (fun j => (labelEquiv (A) B j).rep) (labelEquiv (A) B) (fun _ => Iso.refl _)
    (split_of_isAlgClosed B (A)) (IsMultifusionCategory.semisimple (k:=(A)))
  let := ScalarExtension.fusion M d
  let := BraidedFusionCategory.ofExisting M (ScalarExtension (A) M B)
  let r : BraidedBaseChange (A) M B (ScalarExtension (A) M B) :=
    { field := algebraMap (A) M, F := ScalarExtension.of (A) M B
      map_smul := ScalarExtension.of_smul (A) M B
      finrank := fun U V => (ScalarExtension.finrank (K:=(A)) M U V).symm }
  obtain ⟨sup⟩ := r.common.slight s
  exact ⟨⟨⟨_,sup⟩,{ B := B, left := a.comparison h, right := .refl },
    a.common.globalFPDim.symm.trans r.common.globalFPDim⟩⟩

variable {L M : Type*} [Field L] [Field M] [IsAlgClosed L] [IsAlgClosed M]
    [CharZero L] [CharZero M]

theorem exists_descent [Algebra K L] [IsAlgClosed K] [CharZero K]
    (e : K ≃+* algebraicClosure ℚ L)
    (he : BraidedBaseChange.scalarMap e = algebraMap K L) (X : Model L) :
    Nonempty (Realization K K X) := by
  obtain ⟨B,c,b,a,h⟩ := BraidedBaseChange.exists_descent e X.C
  obtain ⟨s⟩ := a.commonSymm.slight X.base
  exact ⟨⟨⟨B,s⟩,a.down (h.trans he),a.common.globalFPDim.symm⟩⟩

variable [IsAlgClosed K] [Algebra K L] [Algebra K M]
    {X Y Z : Model L} (x : Realization K M X) (y : Realization K M Y) (z : Realization K M Z)

theorem equiv (e : LinearBraidedEquivalence L X.C Y.C) :
    Nonempty (LinearBraidedEquivalence M x.model.C y.model.C) := by
  obtain ⟨i,_⟩ := x.compare.embedding y.compare
    { F := e.equiv.functor, ff := e.equiv.fullyFaithfulFunctor }
  let := FusionImage.isEquivalence_of_globalFPDim M i.F i.ff
    (x.dim.symm.trans ((fusionGlobalFPDim_equivalence L e.equiv).trans y.dim))
  exact ⟨{ equiv := i.F.asEquivalence, braided := i.braided, additive := i.additive,
           linear := i.linear }⟩

theorem product (p : Product X Y Z) : Nonempty (Product x.model y.model z.model) := by
  obtain ⟨i,hi⟩ := x.compare.embedding z.compare p.left
  obtain ⟨j,hj⟩ := y.compare.embedding z.compare p.right
  have comm : ∀ V T, Centralizes (i.F.obj V) (j.F.obj T) := by
    intro V T
    obtain ⟨U,a⟩ := hi V
    obtain ⟨W,b⟩ := hj T
    exact z.compare.centralizes a b (p.centralizes U W)
  let := SimpleClass.fintype L Z.C
  obtain ⟨_,⟨q⟩⟩ := exists_product_of_dimension (X:=x.model) (Y:=y.model) i j comm
    (by rw [← x.dim,← y.dim,← z.dim,p.fpDim])
  exact ⟨⟨q.left,q.right,q.centralizer,q.base_transparent⟩⟩

end Realization
end CatLib.SuperWitt
