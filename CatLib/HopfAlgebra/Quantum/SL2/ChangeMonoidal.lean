/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:23:04 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.ChangeGenerators

/-! # Tensor structure of the change of generators

The tensorator is the identity on the product basis. The unit map
identifies the two singleton bases of the trivial representation.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2.Generators.Summand
open CategoryTheory MonoidalCategory Matrix
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {k : Type} [Field k] {G H : Generators k} (r : Refines G H)

local notation "F" => change r
local notation "V" => G.J G.one
local notation "U" => H.J H.one

theorem unit_intertwines (m : Matrix V U k) :
    DividedIntertwines (G.act G.one) (H.act H.one) m where
  basic g := by
    obtain ⟨e,f,h,l⟩ := G.unit_ops
    obtain ⟨e',f',h',l'⟩ := H.unit_ops
    cases g <;> simp [e,f,h,l,e',f',h',l']
  powers d n := by
    rw [G.unit_power, H.unit_power]
    split <;> simp
  weights i j _ := (G.unit_weight i).trans (H.unit_weight j).symm

/-- Identify the singleton bases of the generating units. -/
def changeVacuum : 𝟙_ (Summand H) ≅ (F).obj (𝟙_ (Summand G)) :=
  permIso _ _ (Equiv.ofUnique V U) (unit_intertwines (G := G) (H := H) _)

/-- The isomorphism of tensor products is the identity matrix. -/
def changeTensor (X Y : Summand G) :
    (F).obj X ⊗ (F).obj Y ≅ (F).obj (X ⊗ Y) where
  hom := ⟨(1 : Matrix (X.I × Y.I) (X.I × Y.I) k), by
    change DividedIntertwines (DividedOperators.tensor G.u X.act Y.act)
      (DividedOperators.tensor H.u X.act Y.act) _
    rw [r.parameter]
    exact .id _⟩
  inv := ⟨(1 : Matrix (X.I × Y.I) (X.I × Y.I) k), by
    change DividedIntertwines (DividedOperators.tensor H.u X.act Y.act)
      (DividedOperators.tensor G.u X.act Y.act) _
    rw [r.parameter]
    exact .id _⟩
  hom_inv_id := Subtype.ext (Matrix.one_mul _)
  inv_hom_id := Subtype.ext (Matrix.one_mul _)

local notation "E" => Matrix.submatrix (1 : Matrix U U k) (Equiv.ofUnique V U) id

/-- Strong monoidality before taking any quotient. -/
def changeCore : (F).CoreMonoidal where
  εIso := changeVacuum r
  μIso := changeTensor r
  μIso_hom_natural_left f Z := by
    apply Subtype.ext
    exact (Matrix.one_mul (f.val ⊗ₖ (1 : Matrix Z.I Z.I k))).trans (Matrix.mul_one _).symm
  μIso_hom_natural_right Z f := by
    apply Subtype.ext
    exact (Matrix.one_mul ((1 : Matrix Z.I Z.I k) ⊗ₖ f.val)).trans (Matrix.mul_one _).symm
  associativity X Y Z := by
    apply Subtype.ext
    let L := (1 : Matrix ((X.I × Y.I) × Z.I) ((X.I × Y.I) × Z.I) k)
    let R := (1 : Matrix (X.I × Y.I × Z.I) (X.I × Y.I × Z.I) k)
    let A := L.submatrix (Equiv.prodAssoc X.I Y.I Z.I).symm id
    change (A * L) * ((1 : Matrix (X.I × Y.I) (X.I × Y.I) k) ⊗ₖ (1 : Matrix Z.I Z.I k)) =
      (R * ((1 : Matrix X.I X.I k) ⊗ₖ (1 : Matrix (Y.I × Z.I) (Y.I × Z.I) k))) * A
    unfold L R
    rw [one_kronecker_one, one_kronecker_one, Matrix.mul_one, Matrix.mul_one,
      Matrix.one_mul, Matrix.one_mul]
  left_unitality X := by
    apply Subtype.ext
    let I := (1 : Matrix X.I X.I k)
    change I.submatrix id (Equiv.uniqueProd X.I U) =
      (I.submatrix id (Equiv.uniqueProd X.I V) * (1 : Matrix (V × X.I) (V × X.I) k)) * (E ⊗ₖ I)
    rw [Matrix.mul_one]
    ext i j
    simp [I, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
      Matrix.kroneckerMap_apply, Subsingleton.elim (default : U) j.1]
    split <;> simp
  right_unitality X := by
    apply Subtype.ext
    let I := (1 : Matrix X.I X.I k)
    change I.submatrix id (Equiv.prodUnique X.I U) =
      (I.submatrix id (Equiv.prodUnique X.I V) * (1 : Matrix (X.I × V) (X.I × V) k)) * (I ⊗ₖ E)
    rw [Matrix.mul_one]
    ext i j
    simp [I, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
      Matrix.kroneckerMap_apply, Subsingleton.elim (default : U) j.2]
    split <;> simp

instance : (change r).Monoidal := (changeCore r).toMonoidal

/-- The two canonical tensorators are compatible with the specified
unit and counit of the equivalence. -/
instance changeEquivalence_isMonoidal (s : Refines H G) :
    (changeEquivalence r s).IsMonoidal where
  leftAdjoint_ε := by
    apply Subtype.ext
    change (1 : Matrix V V k).submatrix (Equiv.ofUnique U V) id =
      (1 : Matrix U U k).submatrix id (Equiv.ofUnique V U) * (1 : Matrix V V k)
    rw [Matrix.mul_one]
    ext i j
    simp [Matrix.one_apply, Subsingleton.elim (default : V) j, Subsingleton.elim (default : U) i]
  leftAdjoint_μ X Y := by
    apply Subtype.ext
    let I := (1 : Matrix (X.I × Y.I) (X.I × Y.I) k)
    change I = (((1 : Matrix X.I X.I k) ⊗ₖ (1 : Matrix Y.I Y.I k)) * I) * I
    rw [one_kronecker_one, Matrix.one_mul, Matrix.one_mul]

end CatLib.QuantumSL2.Generators.Summand
