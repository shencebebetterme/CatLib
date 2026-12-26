/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:43:43 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.PositiveSymmetry
public import CatLib.FusionCategory.Grading.Adjoint
public import CatLib.FusionCategory.GradedComponents
public import CatLib.TensorCategory.Ribbon.SMatrix

/-! # The sign grading of a symmetric fusion category

The grading group is the two-element group of integer units. A tensor
involution acts by a sign on each simple, and naturality forces multiplication
of signs on every constituent of a tensor product. For the parity of a
positive modification, the signs are determined by the original dimensions.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

namespace Parity
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type*} [Category* C] [FusionCategory k C] (p : Parity C)

omit [CharZero k] in
/-- Schur’s lemma restricts a tensor involution on a simple to a sign. -/
theorem exists_sign (i : SimpleClass C) :
    ∃ a : ℤˣ, p.app i.rep = ((a : ℤ) : k) • 𝟙 i.rep := by
  obtain ⟨z, hz⟩ := endomorphism_simple_eq_smul_id k (p.app i.rep)
  have sq : z ^ 2 = 1 := by
    apply smul_left_injective k (id_nonzero i.rep)
    have e := p.square i.rep
    rw [← hz, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul] at e
    simpa only [pow_two, one_smul] using e
  rcases sq_eq_one_iff.mp sq with h | h
  · exact ⟨1, by simp [← hz, h]⟩
  · exact ⟨-1, by simp [← hz, h]⟩

variable [Fintype (SimpleClass C)]

/-- The possibly nonfaithful grading associated to a tensor involution. -/
def grading : FusionGrading k C ℤˣ where
  degree i := (p.exists_sign k i).choose
  mul_degree i j l hn := by
    obtain ⟨f, hf⟩ := (fusion_coeff_ne_zero_iff k i j l).mp hn
    apply Units.ext
    apply Int.cast_injective (α := k)
    apply smul_left_injective k hf
    have e := p.natural f
    rw [p.tensor, (p.exists_sign k i).choose_spec, (p.exists_sign k j).choose_spec,
      (p.exists_sign k l).choose_spec] at e
    simpa only [Units.val_mul, Int.cast_mul, tensorHom_def, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, id_whiskerRight, whiskerLeft_id, Linear.comp_smul,
      Linear.smul_comp, Category.comp_id, Category.id_comp, smul_smul, mul_comm] using! e.symm

/-- A homogeneous object carries the sign of its component on the whole object. -/
theorem app_of_component {X : C} {g : ℤˣ} (hx : (p.grading k).component k C g X) :
    p.app X = ((g : ℤ) : k) • 𝟙 X := by
  refine Semisimple.map_ext_simple (𝟭 C) (IsMultifusionCategory.semisimple (k := k) X) ?_
  intro i f
  change f ≫ p.app X = f ≫ _
  by_cases hf : f = 0
  · rw [hf, zero_comp, zero_comp]
  rw [p.natural, (p.exists_sign k i).choose_spec, ← hx i ⟨f, hf⟩,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  rfl

end Parity

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [SymmetricCategory C]
  [Fintype (SimpleClass C)]

/-- EGNO's sign conditions on *all* objects of the two components. -/
def FusionGrading.HasDimensionSigns (γ : FusionGrading ℂ C ℤˣ) : Prop :=
  (∀ X : C, γ.component ℂ C 1 X → ∃ n : ℕ, symmetricDimension ℂ X = n) ∧
  (∀ X : C, γ.component ℂ C (-1) X → ¬ IsZero X →
    ∃ n : ℕ, 0 < n ∧ symmetricDimension ℂ X = -(n : ℂ))

/-- Multiplication by the sign recovers the positive dimension of a homogeneous object. -/
theorem Parity.signed_dimension (p : Parity C)
    (h : letI := p.koszul ℂ; IsPositiveSymmetric C)
    {X : C} {g : ℤˣ} (hx : (p.grading ℂ).component ℂ C g X) :
    ((g : ℤ) : ℂ) * symmetricDimension ℂ X = (fusionFPDim ℂ X : ℂ) := by
  have e := (p.dimension_koszul ℂ X).symm.trans
    (letI := p.koszul ℂ; IsPositiveSymmetric.dim_eq h X)
  rw [p.app_of_component ℂ hx, map_smul, smul_eq_mul,
    ribbonTrace_id_eq_pivotalDimension] at e
  exact e

private theorem signs_unique (γ δ : FusionGrading ℂ C ℤˣ)
    (h : γ.HasDimensionSigns) (h' : δ.HasDimensionSigns) : γ = δ := by
  have clash (a b : FusionGrading ℂ C ℤˣ) (ha : a.HasDimensionSigns)
      (hb : b.HasDimensionSigns) (i : SimpleClass C)
      (ea : a.degree i = 1) (eb : b.degree i = -1) : False := by
    obtain ⟨m, hm⟩ := ha.1 _ ((a.component_simple_rep _ i).mpr ea)
    obtain ⟨n, hn, hneg⟩ := hb.2 _ ((b.component_simple_rep _ i).mpr eb) (Simple.not_isZero _)
    have eq : (m : ℂ) + n = 0 := by rw [← hm, hneg, neg_add_cancel]
    rw [← Nat.cast_add, Nat.cast_eq_zero] at eq
    omega
  have same : γ.degree = δ.degree := by
    funext i
    rcases Int.units_eq_one_or (γ.degree i) with e | e <;>
      rcases Int.units_eq_one_or (δ.degree i) with e' | e'
    · exact e.trans e'.symm
    · exact (clash γ δ h h' i e e').elim
    · exact (clash δ γ h' h i e' e).elim
    · exact e.trans e'.symm
  rcases γ with ⟨a, ha⟩
  rcases δ with ⟨b, hb⟩
  change a = b at same
  subst b
  rfl

/-- EGNO 9.9.14. The dimension signs specify a unique grading, including
the case where no nonzero object is odd. -/
theorem existsUnique_signGrading (C : Type*) [Category* C] [FusionCategory ℂ C]
    [SymmetricCategory C] [Fintype (SimpleClass C)] :
    ∃! γ : FusionGrading ℂ C ℤˣ, γ.HasDimensionSigns := by
  obtain ⟨p, hp⟩ := exists_positive_symmetry C
  have nat (X : C) : ∃ d : ℕ, fusionFPDim ℂ X = d := by
    obtain ⟨z, hz⟩ := integral_of_symmetric X
    have nonneg : 0 ≤ fusionFPDim ℂ X := (TensorCategory.FrobeniusPerron.FPdim_nonneg _)
    rw [hz] at nonneg
    have hz' : 0 ≤ z := by exact_mod_cast nonneg
    exact ⟨z.toNat, by rw [hz, ← Int.cast_natCast, Int.toNat_of_nonneg hz']⟩
  have signs : (p.grading ℂ).HasDimensionSigns := by
    constructor
    · intro X hx
      obtain ⟨d, hd⟩ := nat X
      exact ⟨d, by simpa [hd] using p.signed_dimension hp hx⟩
    · intro X hx nz
      obtain ⟨d, hd⟩ := nat X
      have pos := fusionFPDim_pos_of_nonzero ℂ X nz
      rw [hd] at pos
      refine ⟨d, by exact_mod_cast pos, ?_⟩
      have e := p.signed_dimension hp hx
      simpa [hd, neg_eq_iff_eq_neg] using e
  exact ⟨_, signs, fun γ hγ => signs_unique _ _ hγ signs⟩

end CatLib
