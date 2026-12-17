/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:39:30 +08:00
-/
module

public import CatLib.FusionCategory.SubcategoryProjection
public import CatLib.FusionCategory.SubcategoryProjector

/-! # Projection onto a supported summand

The largest subobject of `X` supported on a fusion subcategory `S` is
also its largest quotient in `S`. The retraction of the inclusion is
unique because the complementary summands have no maps into `S`.
The resulting idempotent acts trivially on every map `X ⊗ n → q` with
`n,q ∈ S`. No braiding is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  (S : ClosedSimpleClasses k C) {X : C} (p : SupportedPart S.property X)

/-- The projection `X → X_S` splitting the inclusion of the supported part. -/
def projection : X ⟶ p.obj := by
  letI := FusionCategory.projective k p.obj
  letI := injective_of_projective p.obj
  exact Injective.factorThru (𝟙 p.obj) p.ι

@[reassoc (attr := simp)]
theorem ι_projection : p.ι ≫ S.projection p = 𝟙 _ := by
  let := FusionCategory.projective k p.obj
  let := injective_of_projective p.obj
  exact Injective.comp_factorThru (𝟙 p.obj) p.ι

/-- Every retraction realizes the same natural support idempotent. -/
theorem projection_eq_projector (π : X ⟶ p.obj) (hπ : p.ι ≫ π = 𝟙 _) :
    π ≫ p.ι = (simpleSupportProjector k S.mem).app X := by
  apply FusionCenter.hom_ext_from_simple k
  intro i f
  rw [comp_simpleSupportProjector S.mem i f]
  split
  next h =>
    obtain ⟨g,rfl⟩ := p.factors ((S.simple_rep i).mpr h) f
    rw [Category.assoc, ← Category.assoc p.ι, hπ, Category.id_comp]
  next h =>
    have z : f ≫ π = 0 := by
      by_contra ne
      exact h (p.supported i ⟨_,ne⟩)
    rw [← Category.assoc, z, zero_comp]

/-- Uniqueness of the projection onto the supported summand. -/
theorem projection_unique (π : X ⟶ p.obj) (hπ : p.ι ≫ π = 𝟙 _) : π = S.projection p :=
  (cancel_mono p.ι).mp ((S.projection_eq_projector p π hπ).trans
    (S.projection_eq_projector p _ (S.ι_projection p)).symm)

/-- Every map `X → Y` with `Y ∈ S` factors through the projection `X → X_S`. -/
theorem projection_ι_comp {Y : C} (h : S.property Y) (f : X ⟶ Y) :
    S.projection p ≫ p.ι ≫ f = f := by
  have e := (simpleSupportProjector k S.mem).naturality f
  change f ≫ (simpleSupportProjector k S.mem).app Y =
    (simpleSupportProjector k S.mem).app X ≫ f at e
  rw [← Category.assoc, S.projection_eq_projector p _ (S.ι_projection p), ← e,
    (S.supportProjector_eq_id_iff _).mpr h, Category.comp_id]

/-- Bending `n` moves the codomain into `S`, so the supported summand of
the first tensor factor suffices to compute the whole map. -/
theorem projection_tensor_right [Fintype (SimpleClass C)] {n q : C}
    (hn : S.property n) (hq : S.property q) (f : X ⊗ n ⟶ q) :
    S.projection p ▷ n ≫ p.ι ▷ n ≫ f = f := by
  let e := tensorRightHomEquiv X n (nᘁ : C) q
  have h := S.projection_ι_comp p (ObjectProperty.prop_tensor hq (S.rightDual_mem hn)) (e f)
  have w := congrArg e.symm h
  unfold e at w
  rwa [tensorRightHomEquiv_symm_naturality, tensorRightHomEquiv_symm_naturality,
    Equiv.symm_apply_apply] at w

end CatLib.ClosedSimpleClasses
