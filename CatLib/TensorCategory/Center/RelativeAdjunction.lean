/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:04:37 +08:00
-/
module

public import CatLib.TensorCategory.Center.RelativeLift
public import CatLib.TensorCategory.FiniteSubcategory

/-! # Right adjoint of the relative center forgetful functor (EGNO 7.17.6)

We keep the representing end visible in the adjunction. In particular,
restricting an ambient family gives the map into this right adjoint.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeEnd

open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {D : Type*} [Category* D] [MonoidalCategory D] {P : ObjectProperty D} [P.IsMonoidal]

variable [RigidCategory D] {V : D} (p : Presentation P V)
local notation "C" => P.FullSubcategory

variable (d : ∀ T : P.FullSubcategory, P (ᘁT.obj))

/-- The induction lift as a relative central morphism. -/
def inducedMap (Z : RelativeCenter P.ι) (f : Z.1 ⟶ V) : Z ⟶ inductionObj p d where
  f := lift p Z f
  comm := lift_comm p d Z f

/-- The inverse to lifting is postcomposition with evaluation at the unit. -/
def adjointEquiv (Z : RelativeCenter P.ι) :
    ((RelativeCenter.forget P.ι).obj Z ⟶ V) ≃ (Z ⟶ inductionObj p d) where
  toFun := inducedMap p d Z
  invFun g := g.f ≫ counit p
  left_inv f := lift_counit p Z f
  right_inv g := by
    apply RelativeCenter.Hom.ext
    change lift p Z (g.f ≫ counit p) = g.f
    rw [lift_natural]
    suffices lift p (inductionObj p d) (counit p) = 𝟙 p.obj by rw [this]; exact Category.comp_id _
    apply (homEquiv p _).injective
    ext T
    rw [homEquiv_app, lift_eval, homEquiv_app]
    erw [id_whiskerRight, Category.id_comp]
    exact crossing_counit p d T

variable (r : ∀ W : D, Presentation P W)

/-- Induction assembled from a choice of universal evaluations. -/
def adjunction : Σ I : D ⥤ RelativeCenter P.ι, RelativeCenter.forget P.ι ⊣ I := by
  let e := fun (Z : RelativeCenter P.ι) (W : D) => adjointEquiv (r W) d Z
  have h : ∀ (Z' Z : RelativeCenter P.ι) (W : D) (f : Z' ⟶ Z)
      (g : (RelativeCenter.forget P.ι).obj Z ⟶ W),
      e Z' W ((RelativeCenter.forget P.ι).map f ≫ g) = f ≫ e Z W g := by
    intro Z' Z W f g
    exact RelativeCenter.Hom.ext (lift_natural (r W) f g)
  exact ⟨Adjunction.rightAdjointOfEquiv (F := RelativeCenter.forget P.ι) e h,
    Adjunction.adjunctionOfEquivRight e h⟩

end CatLib.RelativeEnd

namespace CatLib.RelativeEnd
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {D : Type*} [Category* D] [FiniteTensorCategory k D]
    {P : ObjectProperty D} (h : IsTensorSubcategory P)

/-- The universal objects for an arbitrary tensor subcategory. -/
def finitePresentation (V : D) :
    letI := h.isMonoidal
    Presentation P V := by
  let := h.isMonoidal
  let := h.finiteTensorCategory k
  let := h.isTensorFunctor_inclusion k
  let := h.preservesFiniteColimits_ι
  apply Classical.choice
  obtain ⟨E, ev, bij⟩ := exists_end k P.ι V
  exact ⟨⟨E, ev, bij⟩⟩

/-- The forgetful functor of the relative center has a right adjoint. -/
def finiteAdjunction :
    letI := h.isMonoidal
    Σ I : D ⥤ RelativeCenter P.ι, RelativeCenter.forget P.ι ⊣ I := by
  let := h.isMonoidal
  exact adjunction (fun T => (h.dual T.property).1) (finitePresentation k h)

/-- Evaluate the representing property of the relative end on any test
object. The formula also records the linearity needed for dimensions. -/
def inductionHomEquiv (X V : D) :
    letI := h.isMonoidal
    (X ⟶ ((finiteAdjunction k h).1.obj V).1) ≃ₗ[k]
      (P.ι ⋙ tensorLeft X ⟶ P.ι ⋙ tensorRight V) := by
  let := h.isMonoidal
  let p := finitePresentation k h V
  let r : (X ⟶ p.obj) →ₗ[k] (P.ι ⋙ tensorLeft X ⟶ P.ι ⋙ tensorRight V) :=
    { toFun f := (left P).map f ≫ p.ev
      map_add' f g := by ext; simp [left]
      map_smul' a f := by ext; simp [left] }
  exact LinearEquiv.ofBijective r (p.bij X)

end CatLib.RelativeEnd
