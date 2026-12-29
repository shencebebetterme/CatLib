/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:31:27 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.Rigidity
public import CatLib.CategoryTheory.Linear.MatrixBraiding

/-! # The zested braided fusion category and its simple objects -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] {f : C}
variable {L : C → Prop} [Gluing L] (hf : L f)
variable (nd : IsMugerNondegenerate C)
open DeligneTensorProduct
set_option synthInstance.maxSize 4096


def label (i : SimpleClass C) : Piece hf :=
  ⟨(parity hf i.rep).choose,i.rep,(parity hf i.rep).choose_spec⟩

def generators : SchurGenerators ℂ (simpleLabels.{0} C) (Piece hf) :=
  SchurGenerators.ofFullyFaithful ℂ (Piece.forget hf) (Piece.ff hf)
    (label hf ∘ labelEquiv ℂ C) (labelEquiv ℂ C) (fun _ => Iso.refl _)
    (split_of_isAlgClosed C ℂ) (IsMultifusionCategory.semisimple (k := ℂ))

/-- Finite direct sums with the zested tensor product. -/
def Total (hf : L f) (_ : IsMugerNondegenerate C) := Mat_ (Piece hf)

instance : Category.{0} (Total hf nd) := inferInstanceAs (Category.{0} (Mat_ (Piece hf)))

instance fusion : FusionCategory ℂ (Total hf nd) := by
  let := (Piece.system hf nd).rigid
  exact (generators hf).fusion (Piece.scalars hf)

instance braided (h : IsFermion f) (nondeg : IsMugerNondegenerate C) :
    BraidedCategory (Total h nondeg) :=
  inferInstanceAs (BraidedCategory (Mat_ (Piece h)))

def includePiece : Piece hf ⥤ Total hf nd := Mat_.embedding _

instance : (includePiece hf nd).Monoidal := inferInstanceAs (Mat_.embedding (Piece hf)).Monoidal
instance (h : IsFermion f) (nondeg : IsMugerNondegenerate C) :
    (includePiece h nondeg).Braided := inferInstanceAs (Mat_.embedding (Piece h)).Braided
instance : (includePiece hf nd).Additive := inferInstanceAs (Mat_.embedding (Piece hf)).Additive
instance : (includePiece hf nd).Linear ℂ := inferInstanceAs ((Mat_.embedding (Piece hf)).Linear ℂ)
instance : (includePiece hf nd).Full := inferInstanceAs (Mat_.embedding (Piece hf)).Full
instance : (includePiece hf nd).Faithful := inferInstanceAs (Mat_.embedding (Piece hf)).Faithful

def labels : SimpleClass C ≃ SimpleClass (Total hf nd) :=
  (labelEquiv ℂ C).symm.trans (generators hf).simpleEquiv

def repIso (i : SimpleClass C) :
    (labels hf nd i).rep ≅ (includePiece hf nd).obj (label hf i) :=
  (generators hf).repIso ((labelEquiv ℂ C).symm i) ≪≫
    (includePiece hf nd).mapIso (eqToIso (congrArg (label hf) ((labelEquiv ℂ C).apply_symm_apply i)))

instance : Fintype (SimpleClass (Total hf nd)) := by
  let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  exact Fintype.ofEquiv (SimpleClass C) (labels hf nd)

end CatLib.Fermionic.Zest
