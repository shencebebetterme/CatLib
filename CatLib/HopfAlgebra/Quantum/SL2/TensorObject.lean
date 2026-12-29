/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:26:58 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.Reassociate

/-! # Tensor products of arbitrary presented summands

The carrier always has the product basis. For a right factor given by
a word we append its letters and rebracket at each step. For a general
right factor we flatten the resulting family of presentations using
its own retraction from a sum of words.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2.Generators
open Matrix CategoryTheory
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {k I J : Type} [Field k] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {G : Generators k}
    {A : DividedOperators k I} {B : DividedOperators k J}

local notation "T" => DividedOperators.tensor G.u
local notation "V" => G.act

namespace Envelope

attribute [local instance] Envelope.finite Envelope.finiteJ Envelope.eqJ

/-- A retract of a retract of a sum of words. -/
def retract (D : Envelope G A) {i : Matrix J I k} {p : Matrix I J k}
    (hi : DividedIntertwines B A i) (hp : DividedIntertwines A B p)
    (h : i * p = 1) : Envelope G B where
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
def append (D : Envelope G A) (b : G.Label) : Envelope G (T A (V b)) where
  S := D.S
  J s := D.J s × G.J b
  moduleAt s := T (D.moduleAt s) (V b)
  word s := (D.word s).append b
  i s := D.i s ⊗ₖ (1 : Matrix (G.J b) (G.J b) k)
  p s := D.p s ⊗ₖ (1 : Matrix (G.J b) (G.J b) k)
  incl s := (D.incl s).product (DividedIntertwines.id _) _
  proj s := (D.proj s).product (DividedIntertwines.id _) _
  total := by
    let := D.finite
    let := D.finiteJ
    simp only [← mul_kronecker_mul,Matrix.mul_one]
    rw [tensor_sum _ _ D.total,one_kronecker_one]

/-- A tensor product with a word, in product-basis coordinates. -/
def tensorWord (D : Envelope G A) (w : Word G B) : Envelope G (T A B) := by
  classical
  apply Classical.choice
  induction w with
  | single b => exact ⟨D.append b⟩
  | @append M _ _ C w b ih =>
    let L := ih.some.append b
    have e := (DividedIntertwines.id (T (T A C) (V b))).associate
    exact ⟨L.retract e e.reindex_inverse (DividedIntertwines.reindex_hom_inv _)⟩

/-- Compose a resolution of the identity with presentations of all its terms.
Used both for tensor products and for biproducts of arbitrary summands. -/
def flatten {S : Type} [Fintype S] {N : S → Type}
    [∀ s, Fintype (N s)] [∀ s, DecidableEq (N s)]
    {C : ∀ s, DividedOperators k (N s)} (L : ∀ s, Envelope G (C s))
    (i : ∀ s, Matrix I (N s) k) (p : ∀ s, Matrix (N s) I k)
    (hi : ∀ s, DividedIntertwines A (C s) (i s))
    (hp : ∀ s, DividedIntertwines (C s) A (p s))
    (ht : ∑ s, i s * p s = 1) : Envelope G A := by
  let _ (s) := (L s).finite
  let _ (s) := (L s).finiteJ
  let _ (s) := (L s).eqJ
  refine {
    S := Σ s, (L s).S
    J := fun z => (L z.1).J z.2
    moduleAt := fun z => (L z.1).moduleAt z.2
    word := fun z => (L z.1).word z.2
    i := fun z => i z.1 * (L z.1).i z.2
    p := fun z => (L z.1).p z.2 * p z.1
    incl := fun z => (hi z.1).comp ((L z.1).incl z.2)
    proj := fun z => ((L z.1).proj z.2).comp (hp z.1)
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
    _ = 1 := ht

/-- Tensor two retracts, flattening the second presentation. -/
def tensor (D : Envelope G A) (D' : Envelope G B) : Envelope G (T A B) := by
  let := D'.finite
  let := D'.finiteJ
  let := D'.eqJ
  let L s := D.tensorWord (D'.word s)
  let i s := (1 : Matrix I I k) ⊗ₖ D'.i s
  let p s := (1 : Matrix I I k) ⊗ₖ D'.p s
  refine flatten L i p (fun s => (DividedIntertwines.id A).product (D'.incl s) G.u)
    (fun s => (DividedIntertwines.id A).product (D'.proj s) G.u) ?_
  calc
    _ = (1 : Matrix I I k) ⊗ₖ (∑ s, D'.i s * D'.p s) := by
      simp only [i,p,← mul_kronecker_mul,Matrix.one_mul]
      ext x y
      simp [Matrix.sum_apply,Finset.mul_sum]
    _ = 1 := by rw [D'.total,one_kronecker_one]

end Envelope

namespace Summand

/-- The ordinary tensor product basis and the specialized divided coproduct. -/
def tensorObj (X Y : Summand G) : Summand G where
  I := X.I × Y.I
  act := T X.act Y.act
  presentation := X.presentation.tensor Y.presentation

/-- The Kronecker product on actual maps. -/
def tensorMap {X X' Y Y' : Summand G} (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorObj X Y ⟶ tensorObj X' Y' :=
  ⟨f.val ⊗ₖ g.val,DividedIntertwines.product f.property g.property G.u⟩

/-- Distinct presentations of the same action define canonically isomorphic objects. -/
def presentationIso (A : DividedOperators k I) (D D' : Envelope G A) :
    (⟨I,A,D⟩ : Summand G) ≅ (⟨I,A,D'⟩ : Summand G) where
  hom := ⟨1,DividedIntertwines.id A⟩
  inv := ⟨1,DividedIntertwines.id A⟩
  hom_inv_id := Subtype.ext (Matrix.one_mul _)
  inv_hom_id := Subtype.ext (Matrix.one_mul _)


variable {X X' X'' Y Y' Y'' : Summand G}

theorem tensorMap_id (X Y : Summand G) : tensorMap (𝟙 X) (𝟙 Y) = 𝟙 (tensorObj X Y) :=
  Subtype.ext Matrix.one_kronecker_one

theorem tensorMap_comp (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    tensorMap (f ≫ f') (g ≫ g') = tensorMap f g ≫ tensorMap f' g' :=
  Subtype.ext (Matrix.mul_kronecker_mul f'.val f.val g'.val g.val)

theorem tensorMap_add_left (f f' : X ⟶ X') (g : Y ⟶ Y') :
    tensorMap (f + f') g = tensorMap f g + tensorMap f' g :=
  Subtype.ext (Matrix.add_kronecker f.val f'.val g.val)

theorem tensorMap_add_right (f : X ⟶ X') (g g' : Y ⟶ Y') :
    tensorMap f (g + g') = tensorMap f g + tensorMap f g' :=
  Subtype.ext (Matrix.kronecker_add f.val g.val g'.val)

theorem tensorMap_smul_left (r : k) (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorMap (r • f) g = r • tensorMap f g :=
  Subtype.ext (Matrix.smul_kronecker r f.val g.val)

theorem tensorMap_smul_right (r : k) (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorMap f (r • g) = r • tensorMap f g :=
  Subtype.ext (Matrix.kronecker_smul r f.val g.val)

end Summand
end CatLib.QuantumSL2.Generators
