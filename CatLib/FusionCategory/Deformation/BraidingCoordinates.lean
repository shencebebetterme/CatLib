/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:24:47 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.AssociatorVariety
public import CatLib.FusionCategory.FusionMultiplicity.BraidingSymbols

/-! # Simultaneous coordinates for recouplings and braidings

The recoupling block uses the full associator coordinate space. The
braiding block uses actual slots, and both orientations share indices.
Extra variables may encode additional constraints.
-/

@[expose] public section
noncomputable section
universe z
namespace CatLib.FusionMultiplicity.Rules

variable {I k U : Type z} {M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    (N : Rules I M)

/-- Coordinate indices for the two orientations of each admissible crossing. -/
abbrev CrossingCoordinate :=
  Σ a b c : I, Bool × N.Slot a b c × N.Slot b a c

/-- Associator coordinates, crossing coordinates, and the auxiliary parameters. -/
abbrev SymbolCoordinate (U : Type z) :=
  AssociatorCoordinate I M ⊕ N.CrossingCoordinate ⊕ U

/-- Forward associator entry. -/
def fCoord (a b c d : I) (p q : Path I M) : N.SymbolCoordinate U :=
  .inl (false,a,b,c,d,p,q)

/-- Inverse associator entry in left-path-first order. -/
def gCoord (a b c d : I) (p q : Path I M) : N.SymbolCoordinate U :=
  .inl (true,a,b,c,d,p,q)

/-- Forward crossing entry. -/
def rCoord (a b c : I) (i : N.Slot a b c) (j : N.Slot b a c) : N.SymbolCoordinate U :=
  .inr (.inl ⟨a,b,c,false,i,j⟩)

/-- Inverse crossing entry with the matrix row specified first. -/
def invRCoord (a b c : I) (j : N.Slot b a c) (i : N.Slot a b c) : N.SymbolCoordinate U :=
  .inr (.inl ⟨a,b,c,true,i,j⟩)

/-- A free auxiliary variable. -/
def extraCoord (u : U) : N.SymbolCoordinate U := .inr (.inr u)

variable [Field k] (A : N.Recoupling k) (B : BraidingSymbols A) (x : U → k)

/-- The affine point of a recoupling equipped with a braiding and additional parameters. -/
def symbolPoint : N.SymbolCoordinate U → k
  | .inl p => A.coordinates p
  | .inr (.inl ⟨a,b,c,false,i,j⟩) => B.R a b c i j
  | .inr (.inl ⟨a,b,c,true,i,j⟩) => B.invR a b c j i
  | .inr (.inr u) => x u

@[simp] theorem symbolPoint_fCoord (a b c d : I) (p q : Path I M) :
    N.symbolPoint A B x (N.fCoord a b c d p q) = A.F a b c d p q := rfl

@[simp] theorem symbolPoint_gCoord (a b c d : I) (p q : Path I M) :
    N.symbolPoint A B x (N.gCoord a b c d p q) = A.G a b c d p q := rfl

@[simp] theorem symbolPoint_rCoord (a b c : I) (i : N.Slot a b c) (j : N.Slot b a c) :
    N.symbolPoint A B x (N.rCoord a b c i j) = B.R a b c i j := rfl

@[simp] theorem symbolPoint_invRCoord (a b c : I) (j : N.Slot b a c) (i : N.Slot a b c) :
    N.symbolPoint A B x (N.invRCoord a b c j i) = B.invR a b c j i := rfl

@[simp] theorem symbolPoint_extraCoord (u : U) :
    N.symbolPoint A B x (N.extraCoord u) = x u := rfl

end CatLib.FusionMultiplicity.Rules
