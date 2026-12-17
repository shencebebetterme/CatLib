/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:26:58 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.Reassociate
public import CatLib.Models.VerlindeTwo.QuotientChannels

/-! # Tensor products of arbitrary presented summands

The carrier always has the product basis. For a right factor given by
a word we append its letters and rebracket at each step. For a general
right factor we flatten the resulting family of presentations using
its own retraction from a sum of words.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo
open Matrix CategoryTheory
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {k I J : Type} [Field k] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {q : k} {hq : IsPrimitiveRoot q 8}
    {A : DividedOperators k I} {B : DividedOperators k J}

local notation "T" => DividedOperators.tensor (parameter hq)
local notation "V" => dividedAction hq

namespace Envelope

attribute [local instance] Envelope.finite Envelope.finiteJ Envelope.eqJ

/-- A retract of a retract of a sum of words. -/
def retract (D : Envelope hq A) {i : Matrix J I k} {p : Matrix I J k}
    (hi : DividedIntertwines B A i) (hp : DividedIntertwines A B p)
    (h : i * p = 1) : Envelope hq B where
  S := D.S
  J := D.J
  moduleAt := D.moduleAt
  word := D.word
  i s := i * D.i s
  p s := D.p s * p
  incl s := hi.comp (D.incl s)
  proj s := (D.proj s).comp hp
  total := by
    let := D.finite
    let := D.finiteJ
    calc
      _ = i * (∑ s, D.i s * D.p s) * p := by
        rw [Matrix.mul_sum,Matrix.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [D.total,Matrix.mul_one,h]

omit [Fintype I] [Fintype J] [DecidableEq J] in
private theorem tensor_sum {S : Type} [Fintype S] (f : S → Matrix I I k)
    (x : Matrix J J k) (h : ∑ s, f s = 1) : ∑ s, f s ⊗ₖ x = (1 : Matrix I I k) ⊗ₖ x := by
  rw [← h]
  ext i j
  simp [Matrix.sum_apply,Finset.sum_mul]

/-- Append one letter of the right-hand word. -/
def append (D : Envelope hq A) (b : Weight) : Envelope hq (T A (V b)) where
  S := D.S
  J s := D.J s × BasisIndex b
  moduleAt s := T (D.moduleAt s) (V b)
  word s := (D.word s).append b
  i s := D.i s ⊗ₖ (1 : Matrix (BasisIndex b) (BasisIndex b) k)
  p s := D.p s ⊗ₖ (1 : Matrix (BasisIndex b) (BasisIndex b) k)
  incl s := (D.incl s).product (DividedIntertwines.id _) _
  proj s := (D.proj s).product (DividedIntertwines.id _) _
  total := by
    let := D.finite
    let := D.finiteJ
    simp only [← mul_kronecker_mul,Matrix.mul_one]
    rw [tensor_sum _ _ D.total,one_kronecker_one]

/-- A tensor product with a word, in product-basis coordinates. -/
def tensorWord (D : Envelope hq A) (w : Word hq B) : Envelope hq (T A B) := by
  classical
  apply Classical.choice
  induction w with
  | single b => exact ⟨D.append b⟩
  | @append M _ _ C w b ih =>
    let L := ih.some.append b
    have e := (DividedIntertwines.id (T (T A C) (V b))).associate
    exact ⟨L.retract e e.reindex_inverse (DividedIntertwines.reindex_hom_inv _)⟩

/-- Tensor two retracts, flattening the second presentation. -/
def tensor (D : Envelope hq A) (D' : Envelope hq B) : Envelope hq (T A B) := by
  let := D'.finite
  let := D'.finiteJ
  let := D'.eqJ
  let L s := D.tensorWord (D'.word s)
  let _ (s) := (L s).finite
  let _ (s) := (L s).finiteJ
  let _ (s) := (L s).eqJ
  let i s := (1 : Matrix I I k) ⊗ₖ D'.i s
  let p s := (1 : Matrix I I k) ⊗ₖ D'.p s
  refine {
    S := Σ s, (L s).S
    J := fun z => (L z.1).J z.2
    moduleAt := fun z => (L z.1).moduleAt z.2
    word := fun z => (L z.1).word z.2
    i := fun z => i z.1 * (L z.1).i z.2
    p := fun z => (L z.1).p z.2 * p z.1
    incl := fun z => ((DividedIntertwines.id A).product (D'.incl z.1) (parameter hq)).comp
      ((L z.1).incl z.2)
    proj := fun z => ((L z.1).proj z.2).comp
      ((DividedIntertwines.id A).product (D'.proj z.1) (parameter hq))
    total := ?_ }
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ s, i s * p s := by
      apply Finset.sum_congr rfl
      intro s _
      calc
        _ = i s * (∑ t, (L s).i t * (L s).p t) * p s := by
          rw [Matrix.mul_sum,Matrix.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by simp only [Matrix.mul_assoc]
        _ = i s * p s := by rw [(L s).total,Matrix.mul_one]
    _ = (1 : Matrix I I k) ⊗ₖ (∑ s, D'.i s * D'.p s) := by
      simp only [i,p,← mul_kronecker_mul,Matrix.one_mul]
      ext x y
      simp [Matrix.sum_apply,Finset.mul_sum]
    _ = 1 := by rw [D'.total,one_kronecker_one]

end Envelope

namespace Summand

/-- The ordinary tensor product basis and the specialized divided coproduct. -/
def tensorObj (X Y : Summand hq) : Summand hq where
  I := X.I × Y.I
  act := T X.act Y.act
  presentation := X.presentation.tensor Y.presentation

/-- The Kronecker product on actual maps. -/
def tensorMap {X X' Y Y' : Summand hq} (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorObj X Y ⟶ tensorObj X' Y' :=
  ⟨f.val ⊗ₖ g.val,DividedIntertwines.product f.property g.property (parameter hq)⟩

/-- Distinct presentations of the same action define canonically isomorphic objects. -/
def presentationIso (A : DividedOperators k I) (D D' : Envelope hq A) :
    (⟨I,A,D⟩ : Summand hq) ≅ (⟨I,A,D'⟩ : Summand hq) where
  hom := ⟨1,DividedIntertwines.id A⟩
  inv := ⟨1,DividedIntertwines.id A⟩
  hom_inv_id := Subtype.ext (Matrix.one_mul _)
  inv_hom_id := Subtype.ext (Matrix.one_mul _)

/-- On two alcove modules the coordinate comparison is the identity matrix. -/
def tensorPairIso (hq : IsPrimitiveRoot q 8) (a b : Weight) :
    tensorObj (alcove hq a) (alcove hq b) ≅ pair hq a b :=
  presentationIso _ _ _

end Summand
end CatLib.VerlindeTwo
