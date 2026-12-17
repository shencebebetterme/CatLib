/-
CatLib adaptation
Authors: Ce Shen
Created: 2026-12-09 09:43:58 +08:00
-/
/-
Adapted from TauCeti.CategoryTheory.Monoidal.FSymbols.Defs (f98bd9c3).
Copyright (c) 2026 The Tau Ceti contributors. Released under Apache 2.0.
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Symbols

/-! # Numerical braidings on fusion rules with multiplicities

Use the CatLib recoupling on the actual allowed slots of each fusion channel. The forward
matrix of the braiding is indexed by channels ab → c in its rows and ba → c in its columns.
The hexagons sum only over admissible slots. CatLib's G takes left-path arguments first
even in the reverse hexagon.
-/

@[expose] public section
namespace CatLib.FusionMultiplicity.Rules
variable {I M k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [Field k] (N : Rules I M)

/-- Basis indices of the fusion space for a single trivalent vertex. -/
abbrev Slot (a b c : I) := {i : M // N.allows a b c i}

variable {N}
/-- An invertible family of R-matrices satisfying both hexagons with a specified recoupling. -/
structure BraidingSymbols (A : N.Recoupling k) where
  R (a b c : I) : Matrix (N.Slot a b c) (N.Slot b a c) k
  invR (a b c : I) : Matrix (N.Slot b a c) (N.Slot a b c) k
  mul_inv (a b c : I) : R a b c * invR a b c = 1
  inv_mul (a b c : I) : invR a b c * R a b c = 1
  hexagon_forward (a b c d e g : I) (i : N.Slot a b e) (j : N.Slot e c d)
      (n : N.Slot c a g) (o : N.Slot b g d) :
    (∑ f : I, ∑ u : N.Slot b c f, ∑ v : N.Slot a f d, ∑ m : N.Slot f a d,
      A.F a b c d (e,i,j) (f,u,v) * R a f d v m * A.F b c a d (f,u,m) (g,n,o)) =
    ∑ p : N.Slot b a e, ∑ q : N.Slot a c g,
      R a b e i p * A.F b a c d (e,p,j) (g,q,o) * R a c g q n
  hexagon_reverse (a b c d f g : I) (u : N.Slot b c f) (v : N.Slot a f d)
      (n : N.Slot c a g) (o : N.Slot g b d) :
    (∑ e : I, ∑ i : N.Slot a b e, ∑ j : N.Slot e c d, ∑ m : N.Slot c e d,
      A.G a b c d (e,i,j) (f,u,v) * R e c d j m * A.G c a b d (g,n,o) (e,i,m)) =
    ∑ p : N.Slot c b f, ∑ q : N.Slot a c g,
      R b c f u p * A.G a c b d (g,q,o) (f,p,v) * R a c g q n

namespace BraidingSymbols
variable {A : N.Recoupling k}

/-- The forward R-matrices determine the inverse matrices and hence all the symbol data. -/
@[ext] theorem ext {B B' : BraidingSymbols A} (h : B.R = B'.R) : B = B' := by
  have hinv : B.invR = B'.invR := by
    funext a b c
    calc
      _ = B.invR a b c * (B'.R a b c * B'.invR a b c) := by rw [B'.mul_inv, Matrix.mul_one]
      _ = _ := by rw [← h, ← Matrix.mul_assoc, B.inv_mul, Matrix.one_mul]
  cases B
  cases B'
  cases h
  cases hinv
  rfl

/-- A braiding forces the two multiplicities to agree without choosing an identification of slots. -/
theorem card_slot_swap (B : BraidingSymbols A) (a b c : I) :
    Fintype.card (N.Slot a b c) = Fintype.card (N.Slot b a c) :=
  Matrix.square_of_invertible _ _ (B.mul_inv a b c) (B.inv_mul a b c)

end BraidingSymbols
end CatLib.FusionMultiplicity.Rules
