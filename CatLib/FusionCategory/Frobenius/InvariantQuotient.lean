/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:56:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.InvariantGeneration
import Mathlib.CategoryTheory.Adjunction.Additive

/-! # Multiplication on the quotient by positive invariants

Associativity makes `R₊ B` a right ideal, and braiding makes it a left
ideal. Multiplication therefore descends to the degreewise cokernels.
The quotient retains the epic products required by Proposition 2.3.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants
open CategoryTheory MonoidalCategory BraidedCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    [BraidedCategory C] (X : C)

/-- Projection onto degree `n` of `B / R₊ B`. -/
def toPositiveQuotient (n : ℕ) : obj X n ⟶ positiveQuotient k X n :=
  cokernel.π (positiveMap k X n)

local notation "Q" => positiveQuotient k X
local notation "q" => toPositiveQuotient k X

instance epi_toPositiveQuotient (n : ℕ) : Epi (q n) :=
  inferInstanceAs (Epi (cokernel.π (positiveMap k X n)))

theorem cast_toPositiveQuotient {n m : ℕ} (h : n = m) :
    eqToHom (congrArg (obj X) h) ≫ q m = q n ≫ eqToHom (congrArg Q h) := by
  subst m
  simp

/-- A section may be chosen independently in each degree. -/
def quotientSection (n : ℕ) : Q n ⟶ obj X n := by
  let : Projective (Q n) := projective_of_semisimple (IsMultifusionCategory.semisimple k) _
  exact Projective.factorThru (𝟙 (Q n)) (q n)

local notation "s" => quotientSection k X

@[reassoc (attr := simp)]
theorem quotientSection_comp (n : ℕ) : s n ≫ q n = 𝟙 (Q n) := by
  let : Projective (Q n) := projective_of_semisimple (IsMultifusionCategory.semisimple k) _
  exact Projective.factorThru_comp _ _

private theorem project_left (a b : ℕ) :
    (q a ≫ s a) ▷ obj X b ≫ mul X a b ≫ q (a+b) = mul X a b ≫ q (a+b) := by
  let adj := tensorRightAdjunction (obj X b) (obj X b)ᘁ
  let f := adj.homEquiv (obj X a) (Q (a+b)) (mul X a b ≫ q (a+b))
  have hf : positiveMap k X a ≫ f = 0 := by
    apply biproduct.hom_ext'
    intro i
    rw [positiveMap, biproduct.ι_desc_assoc, comp_zero]
    unfold f
    rw [← Adjunction.homEquiv_naturality_left]
    change adj.homEquiv _ _ (positiveAction k X i ▷ obj X b ≫ mul X a b ≫ q (a+b)) = _
    rw [positiveAction, ← Category.assoc, actTo_mul, Category.assoc, toPositiveQuotient,
      actTo_cokernel, comp_zero, Adjunction.homAddEquiv_zero]
  have hd : q a ≫ cokernel.desc _ f hf = f := cokernel.π_desc ..
  apply (adj.homEquiv _ _).injective
  change adj.homEquiv _ _ ((tensorRight (obj X b)).map (q a ≫ s a) ≫ _) = f
  rw [Adjunction.homEquiv_naturality_left]
  change (q a ≫ s a) ≫ f = f
  rw [← hd, Category.assoc, quotientSection_comp_assoc]

private theorem project_right (a b : ℕ) :
    obj X a ◁ (q b ≫ s b) ≫ mul X a b ≫ q (a+b) = mul X a b ≫ q (a+b) := by
  apply (cancel_epi (β_ (obj X b) (obj X a)).hom).mp
  rw [← braiding_naturality_left_assoc, reassoc_of% (braiding_mul X b a),
    cast_toPositiveQuotient k X (Nat.add_comm b a), reassoc_of% (project_left k X b a)]

/-- The quotient product, characterized below by its pullback to `Bₐ ⊗ Bᵦ`. -/
def quotientMul (a b : ℕ) : Q a ⊗ Q b ⟶ Q (a+b) :=
  (s a ⊗ₘ s b) ≫ mul X a b ≫ q (a+b)

local notation "m" => quotientMul k X

@[reassoc]
theorem toPositiveQuotient_mul (a b : ℕ) :
    (q a ⊗ₘ q b) ≫ m a b = mul X a b ≫ q (a+b) := by
  rw [quotientMul, tensorHom_comp_tensorHom_assoc, tensorHom_def, Category.assoc,
    project_right, project_left]

instance epi_quotientMul (a b : ℕ) : Epi (m a b) :=
  epi_of_epi_fac (toPositiveQuotient_mul k X a b)

theorem quotientMul_braiding (a b : ℕ) :
    (β_ (Q a) (Q b)).hom ≫ m b a = m a b ≫ eqToHom (congrArg Q (Nat.add_comm a b)) := by
  rw [quotientMul, quotientMul, ← braiding_naturality_assoc, reassoc_of% (braiding_mul X a b),
    cast_toPositiveQuotient k X (Nat.add_comm a b), Category.assoc, Category.assoc]

theorem quotientMul_assoc (a b c : ℕ) :
    m a b ▷ Q c ≫ m (a+b) c ≫ eqToHom (congrArg Q (Nat.add_assoc a b c)) =
      (α_ (Q a) (Q b) (Q c)).hom ≫ Q a ◁ m b c ≫ m a (b+c) := by
  have h : Epi ((q a ⊗ₘ q b) ⊗ₘ q c) := by
    refine epi_of_epi_fac (f := ((s a ⊗ₘ s b) ⊗ₘ s c)) (h := 𝟙 _) ?_
    simp only [tensorHom_comp_tensorHom, quotientSection_comp, id_tensorHom_id]
  apply (cancel_epi ((q a ⊗ₘ q b) ⊗ₘ q c)).mp
  rw [tensorHom_comp_whiskerRight_assoc, toPositiveQuotient_mul,
    ← whiskerRight_comp_tensorHom_assoc, toPositiveQuotient_mul_assoc,
    associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc, toPositiveQuotient_mul,
    ← whiskerLeft_comp_tensorHom_assoc, toPositiveQuotient_mul,
    ← cast_toPositiveQuotient k X (Nat.add_assoc a b c), reassoc_of% (mul_assoc X a b c)]

/-- The quotient does not change degree zero. -/
instance isIso_toPositiveQuotient_zero : IsIso (q 0) := by
  have h : positiveMap k X 0 ≫ 𝟙 _ = 0 := by
    apply biproduct.hom_ext'
    intro i
    exact Fin.elim0 i.1
  have hq : q 0 ≫ cokernel.desc _ (𝟙 _) h = 𝟙 _ := cokernel.π_desc ..
  refine ⟨cokernel.desc _ (𝟙 _) h, hq, ?_⟩
  apply (cancel_epi (q 0)).mp
  rw [← Category.assoc, hq, Category.id_comp, Category.comp_id]

/-- The unit in the quotient algebra. -/
def quotientUnit : 𝟙_ C ≅ Q 0 := asIso (π X 0 ≫ q 0)

theorem quotientMul_unit (a : ℕ) :
    Q a ◁ (quotientUnit k X).hom ≫ m a 0 = (ρ_ _).hom := by
  have h : Epi (q a ▷ 𝟙_ C) := by
    refine epi_of_epi_fac (f := s a ▷ 𝟙_ C) (h := 𝟙 _) ?_
    rw [← comp_whiskerRight, quotientSection_comp, id_whiskerRight]
  apply (cancel_epi (q a ▷ 𝟙_ C)).mp
  rw [quotientUnit, asIso_hom, ← tensorHom_def_assoc, ← whiskerLeft_comp_tensorHom_assoc,
    toPositiveQuotient_mul, ← Category.assoc, mul_unit]
  exact (rightUnitor_naturality (q a)).symm

theorem unit_quotientMul (a : ℕ) :
    (quotientUnit k X).hom ▷ Q a ≫ m 0 a ≫ eqToHom (congrArg Q (Nat.zero_add a)) =
      (λ_ _).hom := by
  rw [← quotientMul_braiding k X 0 a, braiding_naturality_left_assoc,
    quotientMul_unit, braiding_rightUnitor]

end CatLib.Frobenius.BraidCoinvariants
