/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:16:34 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.ExtensionTransfer
public import CatLib.FusionCategory.Witt.ScalarExtension.Transport
public import CatLib.FusionCategory.Witt.ScalarExtension.SmallForm

/-!
# Simultaneous change of field for braided embeddings

Keep the ground field and both scalar maps fixed while varying the
category. The additive comparison supplied by specialization suffices to
identify the objects in the transported images, so simultaneous transfer
preserves centralization.

Part of the super-Witt kernel theorem in quantum-topology 4934c65,
R0765, copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory ScalarExtension
open scoped Classical TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts ScalarExtension.linear ScalarExtension.monoidalLinear
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 200000

/-- Braided equivalences from the two realizations of a single form.
All comparisons in a diagram use the same two field embeddings. -/
structure BraidedScalarComparison (K : Type) (L M : Type*) [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] (C D : Type*) [Category* C] [Category* D]
    [BraidedFusionCategory L C] [BraidedFusionCategory M D] where
  B : Type 1
  [cat : Category.{0} B]
  [fusion : BraidedFusionCategory K B]
  left : LinearBraidedEquivalence L (ScalarExtension K L B) C
  right : LinearBraidedEquivalence M (ScalarExtension K M B) D

attribute [instance] BraidedScalarComparison.cat BraidedScalarComparison.fusion

namespace BraidedScalarComparison
variable {K : Type} {L M : Type*} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M]
    {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
    [BraidedFusionCategory L C] [BraidedFusionCategory M D]
    [BraidedFusionCategory L C'] [BraidedFusionCategory M D']
    (r : BraidedScalarComparison K L M C D)

/-- An object and its image under change of field admit a common lift. -/
def Correspond (X : C) (Y : D) : Prop :=
  ∃ U : r.B, Nonempty (r.left.equiv.functor.obj ((of K L r.B).obj U) ≅ X) ∧
    Nonempty (r.right.equiv.functor.obj ((of K M r.B).obj U) ≅ Y)

theorem centralizes {X Y : C} {X' Y' : D}
    (a : r.Correspond X X') (b : r.Correspond Y Y')
    (h : Centralizes X Y) : Centralizes X' Y' := by
  obtain ⟨U,⟨i⟩,⟨i'⟩⟩ := a
  obtain ⟨V,⟨j⟩,⟨j'⟩⟩ := b
  have p := ((h.of_mono_right j.hom).symm.of_mono_right i.hom).symm
  have q := (centralizes_map_iff (of K L r.B ⋙ r.left.equiv.functor) U V).mp p
  have t := (centralizes_map_iff (of K M r.B ⋙ r.right.equiv.functor) U V).mpr q
  exact ((t.of_mono_right j'.inv).symm.of_mono_right i'.inv).symm

variable [IsAlgClosed K]
    (s : BraidedScalarComparison K L M C' D')

include r in
/-- Transport an embedding by specializing the tensorator and re-extending
scalars. Every object of the new image corresponds to one in the old image. -/
theorem embedding (j : LinearBraidedEmbedding L C C') :
    ∃ i : LinearBraidedEmbedding M D D',
      ∀ Y : D, ∃ X : C, s.Correspond (j.F.obj X) (i.F.obj Y) := by
  let := j.ff.full
  let := j.ff.faithful
  let G := r.left.equiv.functor ⋙ j.F ⋙ s.left.symm.equiv.functor
  obtain ⟨u,⟨e⟩⟩ := ScalarExtension.embedding_descent (K:=K) (L:=L) (U:=s.B) G
    (Functor.FullyFaithful.ofFullyFaithful G)
  let t : Realizes K M (u.F ⋙ of K M s.B) :=
    { hom := fun U V => LinearEquiv.baseChange K M _ _
        (LinearEquiv.ofBijective (u.F.mapLinearMap K) (u.ff.map_bijective U V))
      map := fun _ => rfl }
  let H := r.right.symm.equiv.functor ⋙ t.lift ⋙ s.right.equiv.functor
  refine ⟨{ F := H, ff := Functor.FullyFaithful.ofFullyFaithful H },?_⟩
  intro Y
  let U := (r.right.equiv.inverse.obj Y).right
  let X := r.left.equiv.functor.obj ((of K L r.B).obj U)
  exact ⟨X,u.F.obj U,⟨s.left.equiv.functor.mapIso (e.app U).symm ≪≫
    s.left.equiv.counitIso.app (j.F.obj X)⟩,⟨Iso.refl _⟩⟩

end BraidedScalarComparison

namespace BraidedBaseChange
variable {K : Type} {L : Type*} [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    {B : Type 1} [Category.{0} B] [BraidedFusionCategory K B]
    {C : Type*} [Category* C] [BraidedFusionCategory L C]
    (a : BraidedBaseChange K L B C)

theorem realizes_of_eq [Algebra K L] (h : a.field = algebraMap K L) :
    Nonempty (Realizes K L a.F) := by
  have eq : a.field.toAlgebra = ‹Algebra K L› := by
    apply Algebra.algebra_ext
    exact DFunLike.congr_fun h
  have t : @Nonempty (@Realizes K L _ _ a.field.toAlgebra B C _ _ _ _ _ _ a.F) := a.realizes
  rw [eq] at t
  exact t

def comparison [Algebra K L] (h : a.field = algebraMap K L) :
    LinearBraidedEquivalence L (ScalarExtension K L B) C := by
  let t := (a.realizes_of_eq h).some
  let : t.lift.IsEquivalence := {}
  exact { equiv := t.lift.asEquivalence
          braided := inferInstanceAs t.lift.Braided
          additive := inferInstanceAs t.lift.Additive
          linear := inferInstanceAs (t.lift.Linear L) }

def down [Algebra K L] (h : a.field = algebraMap K L) :
    BraidedScalarComparison K L K C B :=
  { B := B, left := a.comparison h, right := (ofEquiv .refl).comparison rfl }

def up [Algebra K L] (h : a.field = algebraMap K L) :
    BraidedScalarComparison K K L B C :=
  { B := B, left := (ofEquiv .refl).comparison rfl, right := a.comparison h }

end BraidedBaseChange
end CatLib
