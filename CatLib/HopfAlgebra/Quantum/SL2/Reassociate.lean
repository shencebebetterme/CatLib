/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:17:00 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.TraceCategory
public import CatLib.HopfAlgebra.Quantum.SL2.DividedAssociativity

/-! # Rebracketing the based tensor words

The presentation of a tensor word is left-associated. Any reindexing
intertwining the full actions exhibits the reindexed module as a summand.
In particular the two three-factor actions give isomorphic objects of the
source category, before imposing any trace relations.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2
open Matrix CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {k I J : Type} [Field k] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {G : Generators k}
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

namespace Generators.Summand

/-- A basis permutation which intertwines the operators gives a source isomorphism. -/
def permIso (X Y : Summand G) (e : Y.I ≃ X.I)
    (h : DividedIntertwines Y.act X.act ((1 : Matrix X.I X.I k).submatrix e id)) : X ≅ Y where
  hom := ⟨_,h⟩
  inv := ⟨_,h.reindex_inverse⟩
  hom_inv_id := Subtype.ext (DividedIntertwines.reindex_inv_hom e)
  inv_hom_id := Subtype.ext (DividedIntertwines.reindex_hom_inv e)

end Generators.Summand

namespace Generators.Word

/-- A tensor-word presentation after changing the basis indices. -/
def reindex (w : Word G A) (B : DividedOperators k J) (e : J ≃ I)
    (h : DividedIntertwines B A ((1 : Matrix I I k).submatrix e _root_.id)) : Summand G where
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
def reindexIso (w : Word G A) (B : DividedOperators k J) (e : J ≃ I)
    (h : DividedIntertwines B A ((1 : Matrix I I k).submatrix e _root_.id)) :
    Summand.ofWord G w ≅ w.reindex B e h :=
  Summand.permIso _ _ e h

end Generators.Word

end CatLib.QuantumSL2
