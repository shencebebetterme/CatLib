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

local notation "ss" => fun X : C => IsMultifusionCategory.semisimple (k := k) X

/-- The projection `X → X_S` splitting the inclusion of the supported part. -/
def projection : X ⟶ p.obj :=
  SupportedPart.retraction (ss) (S := S.mem) p

omit [IsAlgClosed k] in
@[reassoc (attr := simp)]
theorem ι_projection : p.ι ≫ S.projection p = 𝟙 _ :=
  SupportedPart.ι_retraction (ss) (S := S.mem) p

/-- Every retraction realizes the same natural support idempotent. -/
theorem projection_eq_projector (π : X ⟶ p.obj) (hπ : p.ι ≫ π = 𝟙 _) :
    π ≫ p.ι = (simpleSupportProjector k S.mem).app X :=
  SupportedPart.section_eq_projector (ss) (S := S.mem) p π hπ

omit [IsAlgClosed k] in
/-- Uniqueness of the projection onto the supported summand. -/
theorem projection_unique (π : X ⟶ p.obj) (hπ : p.ι ≫ π = 𝟙 _) : π = S.projection p :=
  SupportedPart.retraction_unique (ss) (S := S.mem) p π hπ

omit [IsAlgClosed k] in
/-- Every map `X → Y` with `Y ∈ S` factors through the projection `X → X_S`. -/
theorem projection_ι_comp {Y : C} (h : S.property Y) (f : X ⟶ Y) :
    S.projection p ≫ p.ι ≫ f = f :=
  SupportedPart.retraction_ι_comp (ss) (S := S.mem) p h f

/-- The supported part of the first tensor factor suffices for maps into a supported object. -/
theorem projection_tensor_right {n q : C}
    (hn : S.property n) (hq : S.property q) (f : X ⊗ n ⟶ q) :
    S.projection p ▷ n ≫ p.ι ▷ n ≫ f = f := by
  rw [← Category.assoc,← comp_whiskerRight,S.projection_eq_projector p _ (S.ι_projection p),
    ← S.supportProjector_tensor_right hn]
  refine ((simpleSupportProjector k S.mem).naturality f).symm.trans ?_
  rw [(S.supportProjector_eq_id_iff q).mpr hq]
  exact Category.comp_id _

end CatLib.ClosedSimpleClasses
