/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:10:33 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FixedNormalization
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.Algebra.Polynomial.Lifts

/-! # Divisibility of the coefficients of a conjugate product -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine.Jets
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Polynomial
open scoped nonZeroDivisors
variable {S L R : Type} [CommRing S] [Field L] [CommRing R] [IsDomain R]

def product (O : Set S) [Fintype O] (b : S) :=
  ∏ a : O, (C b * X - C a.val)

theorem product_map (O : Set S) [Fintype O] (b : S) (f : S →+* L)
    {A : Type} [CommRing A] (i : A →+* L) (z : O → A)
    (h : ∀ a, f a.val = f b * i (z a)) :
    (product O b).map f = C (f b ^ Nat.card O) *
      (∏ a, (X - C (z a))).map i := by
  rw [product,Polynomial.map_prod,Polynomial.map_prod,Nat.card_eq_fintype_card,
    map_pow,← Finset.card_univ,← Finset.prod_const,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a _
  rw [Polynomial.map_sub,Polynomial.map_mul,map_X,map_C,map_C,h,map_mul,
    Polynomial.map_sub,map_X,map_C,mul_sub]

theorem product_mul (O : Set S) [Fintype O] (b : S) (f : S →+* L)
    {A : Type} [CommRing A] (i : A →+* L) (z : O → A)
    (h : ∀ a, f a.val = f b * i (z a)) (j : ℕ) :
    ∃ w : A, f ((product O b).coeff j) = f b ^ Nat.card O * i w := by
  rw [← coeff_map,product_map O b f i z h,coeff_C_mul,coeff_map]
  exact ⟨_,rfl⟩

open MulAction
variable {s : LiftRing R}

theorem finite_orbit (s : LiftRing R) : (orbit (Deck R) s).Finite :=
  (deck_locally_constant s).range_finite

theorem product_fixed [Fintype (orbit (Deck R) s)] (b : R) (g : Deck R) (j : ℕ) :
    g • (product (orbit (Deck R) s) (algebraMap R _ b)).coeff j =
      (product (orbit (Deck R) s) (algebraMap R _ b)).coeff j := by
  let f := MulSemiringAction.toRingHom (Deck R) (LiftRing R) g
  let O := orbit (Deck R) s
  let P := product O (algebraMap R _ b)
  have eq : P.map f = P := by
    unfold P product
    rw [Polynomial.map_prod]
    refine Fintype.prod_bijective (fun a : O => g • a) (MulAction.bijective g) _ _ fun a => ?_
    rw [Polynomial.map_sub,Polynomial.map_mul,map_C,map_X,map_C,
      show f (algebraMap R _ b) = _ from deck_base g b]
    rfl
  exact (coeff_map f j (p := P)).symm.trans (congrArg (fun a : (LiftRing R)[X] => a.coeff j) eq)

end CatLib.Frobenius.External.Companion.Affine.Jets
