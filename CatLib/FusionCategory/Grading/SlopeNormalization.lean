/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 17:49:05 +08:00
-/
module

public import CatLib.FusionCategory.GradedComponents
public import CatLib.FusionCategory.Dimension.RegularHom
public import CatLib.FusionCategory.ModularHeight.Slope
public import CatLib.FusionCategory.Sphericalization.PivotalHeight

/-! # Spherical normalization from one homogeneous component

If a component has only one simple class, tensoring that simple by any
neutral object shows that its pivotal and Frobenius–Perron dimensions agree
on the neutral component. For a channel `Z ⟶ X ⊗ Y`, compare the dimensions
of the two neutral objects `Z ⊗ Zᘁ` and `(X ⊗ Y) ⊗ Zᘁ`. Their comparison
makes the ratio of the two dimensions multiplicative on every channel.
It therefore rescales the pivot to one with positive dimensions.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory FusionCenter TensorIdentityAut
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {G : Type*} [Group G] (γ : FusionGrading ℂ C G) (p : PivotalStructure C)

local notation "D" => pivotalDimension ℂ p
local notation "F" => fusionFPDim ℂ

/-- Tensoring a neutral object with the sole simple of one component
computes both dimensions by the same multiplicity. -/
theorem neutral_dimension_of_singleton (x : SimpleClass C)
    (unique : ∀ i, γ.degree i = γ.degree x → i = x)
    (X : C) (hX : γ.component ℂ C 1 X) : D X = (F X : ℂ) := by
  have hx := γ.tensor_support hX ((γ.component_simple_rep _ x).mpr rfl)
  rw [one_mul] at hx
  have cross : D (X ⊗ x.rep) * (F x.rep : ℂ) = (F (X ⊗ x.rep) : ℂ) * D x.rep := by
    rw [pivotalDimension_sum_simples, fusionFPDim_sum_simples ℂ (X ⊗ x.rep), Complex.ofReal_sum,
      Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hz : Module.finrank ℂ (i.rep ⟶ X ⊗ x.rep) = 0
    · simp [hz]
    have eq := unique i (hx i (Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero hz)))
    rw [eq, Complex.ofReal_mul, Complex.ofReal_natCast]
    ring
  have dn : D x.rep ≠ 0 :=
    simple_quantumDimension_ne_zero ℂ (X := x.rep) (p.iso.app x.rep)
  have fn : (F x.rep : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fusionFPDim_rep_pos ℂ x).ne'
  rw [pivotalDimension_tensor, fusionFPDim_tensor, Complex.ofReal_mul, mul_right_comm] at cross
  exact mul_right_cancel₀ fn (mul_right_cancel₀ dn cross)

variable (h : ∀ X : C, γ.component ℂ C 1 X → pivotalDimension ℂ p X = (F X : ℂ))
include h

/-- Agreement of dimensions on the neutral part gives multiplicativity
of their ratio on every simple tensor channel. -/
theorem dimension_ratio_mul (i j l : SimpleClass C) (deg : γ.degree l = γ.degree i * γ.degree j) :
    (F l.rep : ℂ) / D l.rep =
      ((F i.rep : ℂ) / D i.rep) * ((F j.rep : ℂ) / D j.rep) := by
  have hi := (γ.component_simple_rep _ i).mpr rfl
  have hj := (γ.component_simple_rep _ j).mpr rfl
  have hl := (γ.component_simple_rep _ l).mpr deg
  have pair := h _ (γ.neutral_tensor_rightDual ⟨l.rep, hl⟩ ⟨l.rep, hl⟩)
  have triple := h _ (γ.neutral_tensor_rightDual
    ⟨i.rep ⊗ j.rep, γ.tensor_support hi hj⟩ ⟨l.rep, hl⟩)
  dsimp only at pair triple
  simp only [pivotalDimension_tensor, fusionFPDim_tensor, fusionFPDim_dual_rep,
    Complex.ofReal_mul] at pair triple
  have dn (a : SimpleClass C) : D a.rep ≠ 0 :=
    simple_quantumDimension_ne_zero ℂ (X := a.rep) (p.iso.app a.rep)
  have fn : (F l.rep : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fusionFPDim_rep_pos ℂ l).ne'
  rw [div_mul_div_comm, div_eq_div_iff (dn l) (mul_ne_zero (dn i) (dn j))]
  apply mul_right_cancel₀ fn
  linear_combination D i.rep * D j.rep * pair.symm + D l.rep * triple

/-- Any pivot agreeing with FP dimension on the neutral component can
be adjusted to a spherical pivot agreeing with FP dimension on all simples. -/
theorem spherical_of_neutral_dimension :
    ∃ q : PivotalStructure C, q.IsSpherical ∧
      ∀ i : SimpleClass C, pivotalDimension ℂ q i.rep = (F i.rep : ℂ) := by
  have dn (i : SimpleClass C) : D i.rep ≠ 0 :=
    simple_quantumDimension_ne_zero ℂ (X := i.rep) (p.iso.app i.rep)
  have fn (i : SimpleClass C) : (F i.rep : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (fusionFPDim_rep_pos ℂ i).ne'
  let ss := IsMultifusionCategory.semisimple (C := C) ℂ
  let δ : SemisimpleGrading ℂ C ℂˣ := {
    degree i := Units.mk0 ((F i.rep : ℂ) / D i.rep) (div_ne_zero (fn i) (dn i))
    mul_degree i j l nz := by
      have ch := (GrothendieckRing.composition_coeff_ne_zero_iff ℂ ss i j l).mp nz
      exact Units.ext (γ.dimension_ratio_mul p h i j l
        ((γ.tensor_support ((γ.component_simple_rep _ i).mpr rfl)
          ((γ.component_simple_rep _ j).mpr rfl)) l ch)) }
  let s := ofCharacter ℂ ss (δ.lift _)
  let q := p.modify s
  have dim (i : SimpleClass C) : pivotalDimension ℂ q i.rep = (F i.rep : ℂ) := by
    have hs : s.app i.rep = ((F i.rep : ℂ) / D i.rep) • 𝟙 i.rep := by
      rw [show s = ofCharacter ℂ ss (δ.lift _) from rfl, ofCharacter_app]
      rw [show δ.lift _ ((semisimpleUniversalGrading ℂ C).degree i) = δ.degree i from
        δ.lift_degree _ i]
      rfl
    exact (pivotalDimension_modify p s _ _ hs).trans (div_mul_cancel₀ _ (dn i))
  refine ⟨q, (isSpherical_iff_slope q).mpr ?_, dim⟩
  intro i
  let := simple_rightDual ℂ i.rep
  let e := SimpleClass.repOfIso (i.repᘁ : C)
  have ed : pivotalDimension ℂ q (i.repᘁ : C) = pivotalDimension ℂ q (SimpleClass.of (i.repᘁ : C)).rep :=
    congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (pivotalDimension_iso q e.symm)
  rw [pivotalSlope, ed, dim, dim, fusionFPDim_iso ℂ e, fusionFPDim_dual_rep, div_self (fn i)]

omit h in
include p in
/-- A pivotal category with a singleton homogeneous component admits a spherical pivot. -/
theorem spherical_of_singleton (x : SimpleClass C)
    (unique : ∀ i, γ.degree i = γ.degree x → i = x) : AdmitsSphericalStructure C := by
  obtain ⟨q,hq,_⟩ := γ.spherical_of_neutral_dimension p (γ.neutral_dimension_of_singleton p x unique)
  exact ⟨q,hq⟩

end CatLib.FusionGrading
