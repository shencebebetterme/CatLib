/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.BraidRep.Basic
public import Canon.Lemmas.Semisimple.TensorClass

@[expose] public section
/-! # Morphisms into tensor powers of a direct sum -/

open CategoryTheory CategoryTheory.Limits Module MonoidalCategory

universe w v u

namespace CategoryTheory.Semisimple

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The isomorphism `X ⊗ X^{⊗n} ≅ X^{⊗n} ⊗ X`: the tensor power with one more factor on the
left is the tensor power with one more factor on the right. -/
def tensorPowSuccIso (X : C) :
    (n : ℕ) → (BraidRep.tensorPow X (n + 1) ≅ BraidRep.tensorPow X n ⊗ X)
  | 0 => ρ_ X ≪≫ (λ_ X).symm
  | n + 1 => whiskerLeftIso X (tensorPowSuccIso X n) ≪≫ (α_ X (BraidRep.tensorPow X n) X).symm

/-- The isomorphism `X^{⊗(m + n)} ≅ X^{⊗m} ⊗ X^{⊗n}`. -/
def tensorPowAddIso (X : C) (m : ℕ) :
    (n : ℕ) → (BraidRep.tensorPow X (m + n) ≅ BraidRep.tensorPow X m ⊗ BraidRep.tensorPow X n)
  | 0 => (ρ_ (BraidRep.tensorPow X m)).symm
  | n + 1 => whiskerLeftIso X (tensorPowAddIso X m n) ≪≫
      (α_ X (BraidRep.tensorPow X m) (BraidRep.tensorPow X n)).symm ≪≫
      whiskerRightIso (tensorPowSuccIso X m) (BraidRep.tensorPow X n) ≪≫
      α_ (BraidRep.tensorPow X m) X (BraidRep.tensorPow X n)

end Monoidal

end CategoryTheory.Semisimple
