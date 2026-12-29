/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:01:59 +08:00
-/
module

public import CatLib.FusionCategory.SubcategoryProjector
public import CatLib.CategoryTheory.Semisimple.SimpleQuotients
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Dual bases of maps into and out of a simple summand

Composition into a split simple defines a perfect scalar pairing. With
respect to any basis of the multiplicity space, the sum of the associated
inclusions and projections is the canonical isotypic projector. These are
the linear algebra identities used in the averaging argument of EGNO 8.20.3.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits Module
namespace CatLib.Semisimple
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

/-- Extract the scalar of an endomorphism of a simple object. -/
def simpleScalar (X : C) [Simple X] : (X ⟶ X) ≃ₗ[k] k :=
  (End.linearEquiv (X := X) (R := k)).symm.trans
    (AlgEquiv.ofBijective (Algebra.ofId k (End X)) (split_of_isAlgClosed C k X)).symm.toLinearEquiv

theorem simpleScalar_smul_id {X : C} [Simple X] (a : X ⟶ X) :
    simpleScalar k X a • 𝟙 X = a := by
  let e := simpleScalar k X
  exact e.symm_apply_apply a

/-- The scalar by which an inclusion followed by a projection acts on a simple. -/
def simplePairing (X Z : C) [Simple X] : (Z ⟶ X) →ₗ[k] Dual k (X ⟶ Z) :=
  ((Linear.comp (S := k) X Z X).compr₂ (simpleScalar k X).toLinearMap).flip

theorem simplePairing_apply {X Z : C} [Simple X] (g : Z ⟶ X) (f : X ⟶ Z) :
    simplePairing k X Z g f = simpleScalar k X (f ≫ g) := rfl

/-- A map to a simple is uniquely represented by a functional on maps from it.
A nonzero map onto the simple has a section, and the two spaces have the same dimension. -/
def simplePairingEquiv (X Z : C) [Simple X] : (Z ⟶ X) ≃ₗ[k] Dual k (X ⟶ Z) := by
  let P := simplePairing k X Z
  have hi : Function.Injective P := by
    apply (LinearMap.ker_eq_bot.mp ?_)
    apply LinearMap.ker_eq_bot'.mpr
    intro g hz
    by_contra nz
    have := epi_of_nonzero_to_simple nz
    have := (IsMultifusionCategory.semisimple (k := k) Z).isSplitEpi g
    have h := LinearMap.congr_fun hz (section_ g)
    change simpleScalar k X (section_ g ≫ g) = 0 at h
    have e := (simpleScalar_smul_id k (section_ g ≫ g)).symm
    rw [h, zero_smul, IsSplitEpi.id] at e
    exact id_nonzero X e
  refine LinearEquiv.ofBijective P ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi⟩
  rw [Subspace.dual_finrank_eq, simple_hom_finrank_swap k X Z]

variable {ι : Type*} [Fintype ι] (i : SimpleClass C) {Z : C} (b : Basis ι k (i.rep ⟶ Z))

/-- The projections corresponding to the chosen basis of inclusions. -/
def projectionOfBasis (j : ι) : Z ⟶ i.rep := (simplePairingEquiv k i.rep Z).symm (b.coord j)

omit [Fintype ι] in
theorem comp_projectionOfBasis (f : i.rep ⟶ Z) (j : ι) :
    f ≫ projectionOfBasis k i b j = b.repr f j • 𝟙 i.rep := by
  have h := LinearMap.congr_fun ((simplePairingEquiv k i.rep Z).apply_symm_apply (b.coord j)) f
  exact (simpleScalar_smul_id k _).symm.trans (congrArg (· • 𝟙 i.rep) h)

/-- A dual family of inclusions and projections resolves the canonical projector for
any representative of the simple class. This is useful for adjunctions which change
the representative, such as the passage from a simple object to its dual. -/
theorem isotypicProjector_of_dualBasis {S W : C} [Simple S] (b : Basis ι k (S ⟶ W))
    (q : ι → (W ⟶ S)) (dual : ∀ (f : S ⟶ W) (j : ι), f ≫ q j = b.repr f j • 𝟙 S) :
    ∑ j, q j ≫ b j = (simpleSupportProjector k (· = SimpleClass.of S)).app W := by
  have fixed (f : S ⟶ W) : f ≫ (∑ j, q j ≫ b j) = f := by
    rw [Preadditive.comp_sum]
    simp only [← Category.assoc, dual, Linear.smul_comp, Category.id_comp]
    exact b.sum_repr f
  apply FusionCenter.hom_ext_from_simple k
  intro a f
  rw [comp_simpleSupportProjector]
  by_cases h : a = SimpleClass.of S
  · rw [ite_eq_left h]
    obtain ⟨e⟩ : Nonempty (a.rep ≅ S) := SimpleClass.of_eq_iff.mp (by simpa using h)
    calc _ = e.hom ≫ (e.inv ≫ f) ≫ ∑ j, q j ≫ b j := by simp
         _ = _ := by rw [fixed]; simp
  · rw [ite_eq_right h, Preadditive.comp_sum]
    apply Finset.sum_eq_zero
    intro j _
    have z : f ≫ q j = 0 := by
      by_contra nz
      have := isIso_of_hom_simple nz
      exact h (by simpa using SimpleClass.of_eq_iff.mpr ⟨asIso (f ≫ q j)⟩)
    rw [← Category.assoc, z, zero_comp]

/-- Resolving the identity on an isotypic component (EGNO 8.20.3, after (8.76)). -/
theorem sum_projectionOfBasis (Z : C) (b : Basis ι k (i.rep ⟶ Z)) :
    ∑ j, projectionOfBasis k i b j ≫ b j = (simpleSupportProjector k (· = i)).app Z := by
  simpa only [SimpleClass.of_rep] using
    isotypicProjector_of_dualBasis k b (projectionOfBasis k i b) (comp_projectionOfBasis k i b)

/-- A single splitting resolves the canonical isotypic projector when
the simple occurs with multiplicity one. -/
theorem isotypicProjector_of_retract {S W : C} [Simple S]
    (v : Retract S W) (m : Module.finrank k (S ⟶ W) = 1) :
    v.r ≫ v.i = (simpleSupportProjector k (· = SimpleClass.of S)).app W := by
  have hi : v.i ≠ 0 := fun h => id_nonzero _ (by rw [← v.retract,h,Limits.zero_comp])
  have ind : LinearIndependent k (fun _ : Unit => v.i) := linearIndependent_unique_iff.mpr hi
  let b := basisOfLinearIndependentOfCardEqFinrank ind (by rw [Fintype.card_unit,m])
  have hb : (b : Unit → (S ⟶ W)) = fun _ => v.i :=
    coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have dual (f : S ⟶ W) (j : Unit) : f ≫ v.r = b.repr f j • 𝟙 S := by
    have d := congrArg (· ≫ v.r) (b.sum_repr f)
    simpa only [Fintype.sum_unique,hb,Linear.smul_comp,v.retract] using d.symm
  simpa only [Fintype.sum_unique,hb] using
    isotypicProjector_of_dualBasis k b (fun _ => v.r) dual

end CatLib.Semisimple
