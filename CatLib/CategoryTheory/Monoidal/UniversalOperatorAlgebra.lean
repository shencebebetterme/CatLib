/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:11:58 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.OperatorRadical
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # The algebra representing a character quotient

For a universal family `u : S(A)`, the identity operator represents
`η : 𝟙 ⟶ A` and the product of two universal families represents
`μ : A ⊗ A ⟶ A`. The resulting algebra is commutative. Multiplicativity
of the character makes `Hom(𝟙,A)` one-dimensional.
-/

@[expose] public section
noncomputable section
namespace CatLib.OperatorSystem.Character
open CategoryTheory MonoidalCategory OperatorFamily
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
    [Preadditive C] {k : Type*} [Field k] [Linear k C] {W : ℕ → C}
    {S : OperatorSystem k W} {χ : S.Character} {A X Y : C}

/-- Testing against the identity operator recovers the scalar character. -/
theorem Equivalent.eval_eq {a b : OperatorFamily W (𝟙_ C)} (h : χ.Equivalent a b) :
    χ.eval a = χ.eval b := by
  have q := h (unit W) S.one (ρ_ (𝟙_ C)).inv
  simpa only [product_unit_right, pre_comp, Iso.inv_hom_id, pre_id] using q

/-- A scalar family has the same contractions as its character value
times the identity family. -/
theorem equivalent_scalar [MonoidalPreadditive C] [MonoidalLinear k C]
    (χ : S.Character) {a : OperatorFamily W (𝟙_ C)} (ha : a ∈ S.space _) :
    χ.Equivalent a (χ.eval a • unit W) := by
  intro Y c hc t
  let v := t ≫ (λ_ Y).hom
  have h := χ.mul ha (S.pre hc v)
  have eq : a.product (c.pre v) = (a.product c).pre ((𝟙_ C) ◁ v) := by
    simpa using product_natural a c (𝟙 _) v
  rw [eq, pre_comp, ← leftUnitor_inv_naturality] at h
  dsimp only [v] at h
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
  rw [smul_product, smul_pre, map_smul, smul_eq_mul, product_unit_left, pre_comp]
  exact h

namespace IsUniversal
variable {u : OperatorFamily W A} (h : χ.IsUniversal u)

/-- The classifying map of a family of operators modulo the radical. -/
def classify (a : OperatorFamily W X) (ha : a ∈ S.space X) : X ⟶ A :=
  (h.surj a ha).choose

theorem classify_spec (a : OperatorFamily W X) (ha : a ∈ S.space X) :
    χ.Equivalent a (u.pre (h.classify a ha)) := (h.surj a ha).choose_spec

/-- The algebra unit represents the scalar identity operator. -/
def one : 𝟙_ C ⟶ A := h.classify (unit W) S.one

/-- Multiplication is the map representing the product `u · u`. -/
def mul : A ⊗ A ⟶ A := h.classify (u.product u) (S.product h.mem h.mem)

theorem one_spec : χ.Equivalent (unit W) (u.pre h.one) := h.classify_spec _ _

theorem mul_spec : χ.Equivalent (u.product u) (u.pre h.mul) := h.classify_spec _ _

/-- Multiplying representatives corresponds to the map `(f ⊗ g) ≫ μ`. -/
theorem product_spec {a : OperatorFamily W X} {b : OperatorFamily W Y}
    {f : X ⟶ A} {g : Y ⟶ A} (ha : χ.Equivalent a (u.pre f))
    (hb : χ.Equivalent b (u.pre g)) (mb : b ∈ S.space Y) :
    χ.Equivalent (a.product b) (u.pre ((f ⊗ₘ g) ≫ h.mul)) := by
  refine (ha.product hb (S.pre h.mem f) mb (S.pre h.mem g)).trans ?_
  rw [product_natural, ← pre_comp]
  exact h.mul_spec.pre _

theorem id_spec : χ.Equivalent u (u.pre (𝟙 A)) := by rw [pre_id]

/-- Associativity and unitality transfer from the products of families by
injectivity of the classifying map. -/
@[instance_reducible] def algebra : MonObj A where
  one := h.one
  mul := h.mul
  one_mul := by
    have e := h.product_spec h.one_spec id_spec h.mem
    rw [product_unit_left, tensorHom_id] at e
    exact h.inj e.symm
  mul_one := by
    have e := h.product_spec id_spec h.one_spec S.one
    rw [product_unit_right, id_tensorHom] at e
    exact h.inj e.symm
  mul_assoc := by
    have e := h.product_spec h.mul_spec id_spec h.mem
    have d := (h.product_spec id_spec h.mul_spec (S.product h.mem h.mem)).pre (α_ A A A).hom
    rw [product_assoc, tensorHom_id] at e
    rw [id_tensorHom, pre_comp] at d
    exact h.inj (e.symm.trans d)

/-- The braiding interchanges two copies of the universal family. -/
theorem commutative :
    letI := h.algebra
    IsCommMonObj A := by
  let := h.algebra
  constructor
  change (β_ A A).hom ≫ h.mul = h.mul
  have e := h.mul_spec.pre (β_ A A).hom
  rw [pre_comp, ← S.comm h.mem h.mem] at e
  exact h.inj (e.symm.trans h.mul_spec)

variable [MonoidalPreadditive C] [MonoidalLinear k C]

omit [MonoidalLinear k C] in
/-- The unit represents a class of value `1`, so it is nonzero. -/
theorem one_ne_zero : h.one ≠ 0 := by
  intro z
  have e := h.one_spec.eval_eq
  rw [χ.one, z, pre_zero, map_zero] at e
  exact _root_.one_ne_zero e

/-- Every global point is its character value times `η`. -/
theorem scalar_one (f : 𝟙_ C ⟶ A) : χ.eval (u.pre f) • h.one = f := by
  apply h.inj
  rw [pre_smul]
  exact (equivalent_scalar χ (S.pre h.mem f) |>.trans (h.one_spec.smul _)).symm

include h in
/-- The representing algebra is connected, `dim Hom(𝟙,A) = 1`. -/
theorem connected : Module.finrank k (𝟙_ C ⟶ A) = 1 :=
  (finrank_eq_one_iff_of_nonzero' _ h.one_ne_zero).mpr fun f => ⟨_, h.scalar_one f⟩

end IsUniversal
end CatLib.OperatorSystem.Character
