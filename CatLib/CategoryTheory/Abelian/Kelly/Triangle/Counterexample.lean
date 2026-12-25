/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 16:16:51 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Triangle.Obstruction
public import CatLib.CategoryTheory.Abelian.Kelly.Triangle.Generate
public import CatLib.CategoryTheory.Abelian.Kelly.Finite.Product
public import CatLib.CategoryTheory.Abelian.Kelly.Deligne
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Algebraic.Integral


/-! # Corollary 19 of López Franco, with a single abelian category

For the finite completion of the triangular category with vertex rings
k and k[X], the Deligne tensor square does not exist. This construction
does not require any identification of tensor products with power series.
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Triangle
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
open Sketch

open ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts

open CatLib.Kelly.Finite

variable (k R : Type u) [CommRing k] [CommRing R] [Algebra k R]

abbrev CategoryOfPresentations := FiniteClosure k (Vertex k R)

variable [IsNoetherianRing k]

/-- A non-integral element rules out the Deligne tensor square. -/
theorem nonexistence (x : R) (hx : ¬ IsIntegral k x) :
    ¬ HasDeligne k (CategoryOfPresentations k R) (CategoryOfPresentations k R) := by
  intro h
  exact Square.noncoherent k R x hx (abelian_iff.mp ((Finite.criterion k _ _).mp h))

/-- A counterexample over every nonzero Noetherian commutative ring. -/
theorem polynomial [Nontrivial k] :
    Nonempty (Abelian (CategoryOfPresentations k (Polynomial k))) ∧
    ¬ HasDeligne k (CategoryOfPresentations k (Polynomial k))
      (CategoryOfPresentations k (Polynomial k)) :=
  ⟨abelian _ _,nonexistence k _ Polynomial.X
    (fun h => Polynomial.transcendental_X k h.isAlgebraic)⟩

theorem example_exists [Nontrivial k] :
    ∃ (C : Type u) (_ : SmallCategory C) (_ : Abelian C) (_ : Linear k C), ¬ HasDeligne k C C := by
  suffices ∀ (C : Type u) [SmallCategory C] [Preadditive C] [Linear k C] [HasFiniteColimits C],
      Nonempty (Abelian C) ∧ ¬ HasDeligne k C C →
      ∃ (D : Type u) (_ : SmallCategory D) (_ : Abelian D) (_ : Linear k D),
        ¬ HasDeligne k D D from this _ (polynomial k)
  rintro C _ _ _ _ ⟨⟨a⟩,h⟩
  have : HasBinaryBiproducts C := HasBinaryBiproducts.of_hasBinaryCoproducts
  have hp : a.toPreadditive = ‹Preadditive C› := Subsingleton.elim _ _
  cases hp
  exact ⟨C,_,a,_,h⟩

/-- [Corollary 19](https://arxiv.org/abs/1212.1545), in terms of the
bundled Deligne tensor product. The two factors can even be identical. -/
theorem counterexample (K : Type u) [Field K] :
    ∃ (C : Type u) (_ : SmallCategory C) (_ : Abelian C) (_ : Linear K C),
      ∀ (A : Type u) [SmallCategory A] [Abelian A] [Linear K A],
        IsEmpty (DeligneTensorProduct.{u,u+1} K C C A) := by
  obtain ⟨C,c,a,l,h⟩ := example_exists K
  refine ⟨C,c,a,l,fun A _ _ _ => ⟨fun T => ?_⟩⟩
  exact h (hasDeligne_iff.mpr ⟨A,_,_,_,⟨T⟩⟩)

end CatLib.Kelly.Triangle
