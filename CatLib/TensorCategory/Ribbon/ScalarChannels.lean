/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen, shence
Created: 2026-12-30 14:40:20 +08:00
-/
module

public import CatLib.TensorCategory.Braided.Twist
public import CatLib.CategoryTheory.Monoidal.ScalarTensor

/-! # Balancing on channels with specified scalar twists

The three objects may be arbitrary. In particular the identities apply
before invoking Schur's lemma and without assumptions on splitting.
-/

@[expose] public section
namespace CatLib.BraidingTwist
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [CommSemiring k] {C : Type*} [Category* C]
    [MonoidalCategory C] [BraidedCategory C] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C]
    (r : BraidingTwist C) {X Y Z : C}

/-- The two scalar twists determine the tensor product twist as a multiple
of its monodromy. -/
theorem tensor_of_scalars {x y : k} (tx : r.θ.hom.app X = x • 𝟙 X)
    (ty : r.θ.hom.app Y = y • 𝟙 Y) :
    r.θ.hom.app (X ⊗ Y) = (x * y) • (doubleBraiding X Y).hom := by
  rw [r.tensor, tx, ty, TensorIdentityAut.tensor_scalars, Linear.comp_smul, Category.comp_id]

/-- The undivided channel identity works even before verifying that the
specified scalars are units. -/
theorem channel_smul {x y z : k} (tx : r.θ.hom.app X = x • 𝟙 X)
    (ty : r.θ.hom.app Y = y • 𝟙 Y) (tz : r.θ.hom.app Z = z • 𝟙 Z) (f : Z ⟶ X ⊗ Y) :
    (x * y) • (f ≫ (doubleBraiding X Y).hom) = z • f := by
  have h := r.θ.hom.naturality f
  change f ≫ r.θ.hom.app (X ⊗ Y) = r.θ.hom.app Z ≫ f at h
  erw [r.tensor_of_scalars tx ty, tz, Linear.comp_smul, Linear.smul_comp, Category.id_comp] at h
  exact h

private theorem divide_smul {H : Type*} [AddCommMonoid H] [Module k H]
    (a b : kˣ) (x y : H) (h : (a : k) • x = (b : k) • y) : x = ((b / a : kˣ) : k) • y := by
  change a • x = b • y at h
  change x = (b / a) • y
  rw [div_eq_inv_mul, mul_smul, ← h, inv_smul_smul]

variable {x y z : kˣ}

/-- Postcomposition with monodromy acts by the quotient of the three twists. -/
theorem channel_of_scalars (tx : r.θ.hom.app X = (x : k) • 𝟙 X)
    (ty : r.θ.hom.app Y = (y : k) • 𝟙 Y) (tz : r.θ.hom.app Z = (z : k) • 𝟙 Z)
    (f : Z ⟶ X ⊗ Y) :
    f ≫ (doubleBraiding X Y).hom = ((z / (x * y) : kˣ) : k) • f :=
  divide_smul (x * y) z _ _ (r.channel_smul tx ty tz f)

/-- The same quotient acts on a projection by precomposition. -/
theorem projection_of_scalars (tx : r.θ.hom.app X = (x : k) • 𝟙 X)
    (ty : r.θ.hom.app Y = (y : k) • 𝟙 Y) (tz : r.θ.hom.app Z = (z : k) • 𝟙 Z)
    (f : X ⊗ Y ⟶ Z) :
    (doubleBraiding X Y).hom ≫ f = ((z / (x * y) : kˣ) : k) • f := by
  have h := r.θ.hom.naturality f
  change f ≫ r.θ.hom.app Z = r.θ.hom.app (X ⊗ Y) ≫ f at h
  rw [r.tensor_of_scalars tx ty, tz, Linear.comp_smul, Linear.smul_comp, Category.comp_id] at h
  exact divide_smul (x * y) z _ _ h.symm

end CatLib.BraidingTwist
