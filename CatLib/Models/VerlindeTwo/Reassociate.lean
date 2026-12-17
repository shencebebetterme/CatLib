/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:17:00 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.TraceCategory
public import CatLib.Models.VerlindeTwo.DividedAssociativity

/-! # Rebracketing the based tensor words

The presentation of a tensor word is left-associated. Any reindexing
intertwining the full actions exhibits the reindexed module as a summand.
In particular the two three-factor actions give isomorphic objects of the
source category, before imposing any trace relations.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo
open Matrix CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {k I J : Type} [Field k] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {q : k} {hq : IsPrimitiveRoot q 8}
    {A : DividedOperators k I} {B : DividedOperators k J} {e : J ≃ I}

namespace DividedIntertwines

omit [DecidableEq J] in
theorem reindex_inv_hom (e : J ≃ I) :
    (1 : Matrix I I k).submatrix _root_.id e * (1 : Matrix I I k).submatrix e _root_.id = 1 := by
  rw [submatrix_mul_equiv,Matrix.one_mul,submatrix_id_id]

omit [Fintype J] in
theorem reindex_hom_inv (e : J ≃ I) :
    (1 : Matrix I I k).submatrix e _root_.id * (1 : Matrix I I k).submatrix _root_.id e = 1 := by
  rw [← submatrix_mul _ _ e _root_.id e Function.bijective_id,Matrix.one_mul,
    submatrix_one_equiv]

private theorem inverse_intertwines {X : Matrix I I k} {Y : Matrix J J k}
    {T : Matrix J I k} {S : Matrix I J k} (hl : S * T = 1) (hr : T * S = 1)
    (h : Y * T = T * X) : X * S = S * Y := by
  calc
    X * S = S * T * X * S := by rw [hl,Matrix.one_mul]
    _ = S * Y := by
      rw [Matrix.mul_assoc S T,← h,Matrix.mul_assoc,Matrix.mul_assoc Y,hr,Matrix.mul_one]

/-- A change of indices intertwining all the actions has an intertwining inverse. -/
theorem reindex_inverse (h : DividedIntertwines B A ((1 : Matrix I I k).submatrix e _root_.id)) :
    DividedIntertwines A B ((1 : Matrix I I k).submatrix _root_.id e) where
  basic g := inverse_intertwines (reindex_inv_hom e) (reindex_hom_inv e) (h.basic g)
  powers d n := inverse_intertwines (reindex_inv_hom e) (reindex_hom_inv e) (h.powers d n)
  weights i j hij := by
    apply (h.weights j i _).symm
    simpa [Matrix.one_apply,eq_comm] using hij

end DividedIntertwines

namespace Word

/-- A tensor-word presentation after changing the basis indices. -/
def reindex (w : Word hq A) (B : DividedOperators k J) (e : J ≃ I)
    (h : DividedIntertwines B A ((1 : Matrix I I k).submatrix e _root_.id)) : Summand hq where
  I := J
  act := B
  presentation := {
    S := Unit
    J := fun _ => I
    moduleAt := fun _ => A
    word := fun _ => w
    i := fun _ => (1 : Matrix I I k).submatrix e _root_.id
    p := fun _ => (1 : Matrix I I k).submatrix _root_.id e
    incl := fun _ => h
    proj := fun _ => h.reindex_inverse
    total := by
      rw [Fintype.sum_unique]
      exact DividedIntertwines.reindex_hom_inv e }

/-- The reindexed word is isomorphic to the original word. -/
def reindexIso (w : Word hq A) (B : DividedOperators k J) (e : J ≃ I)
    (h : DividedIntertwines B A ((1 : Matrix I I k).submatrix e _root_.id)) :
    Summand.ofWord hq w ≅ w.reindex B e h where
  hom := ⟨_,h⟩
  inv := ⟨_,h.reindex_inverse⟩
  hom_inv_id := Subtype.ext (DividedIntertwines.reindex_inv_hom e)
  inv_hom_id := Subtype.ext (DividedIntertwines.reindex_hom_inv e)

end Word

namespace Summand

variable (hq) (a b c : Weight)
local notation "V" => dividedAction hq
local notation "T" => DividedOperators.tensor (parameter hq)

def leftTriple : Summand hq := ofWord hq (.append (.append (.single a) b) c)

def rightTriple : Summand hq :=
  Word.reindex (.append (.append (.single a) b) c) (T (V a) (T (V b) (V c)))
    (Equiv.prodAssoc _ _ _).symm (DividedIntertwines.id _).associate

/-- The ordinary tensor associator on the full three-factor modules. -/
def tripleIso : leftTriple hq a b c ≅ rightTriple hq a b c :=
  Word.reindexIso (.append (.append (.single a) b) c) (T (V a) (T (V b) (V c)))
    (Equiv.prodAssoc _ _ _).symm (DividedIntertwines.id _).associate

/-- Pass the genuine reassociation map through the categorical quotient. -/
def projectedAssoc :
    (project hq).obj (leftTriple hq a b c) ≅ (project hq).obj (rightTriple hq a b c) :=
  (project hq).mapIso (tripleIso hq a b c)

end Summand
end CatLib.VerlindeTwo
