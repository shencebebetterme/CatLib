/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:06:04 +08:00
-/
module

public import CatLib.TensorCategory.Center.RelativeAdjunction
public import CatLib.TensorCategory.Center.ExtendRelative
public import CatLib.TensorCategory.Center.RelativeDimension

/-! # Dominance of restriction to a relative center (EGNO 7.17.6)

The dual functor in EGNO's proof restricts the half-braiding. On induction
ends it restricts natural transformations, a surjection when tested on
projectives. Every relative central object embeds in such an end.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeEnd

open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {D : Type*} [Category* D] [MonoidalCategory D] {P : ObjectProperty D} [P.IsMonoidal]

variable [RigidCategory D] {V : D} (p : Presentation P V)
local notation "C" => P.FullSubcategory

variable (d : ∀ T : P.FullSubcategory, P (ᘁT.obj)) (r : CentralEnd.Presentation D)

/-- Compare the two induction objects by the ambient counit. -/
def comparison : (RelativeCenter.restrict P.ι).obj (CentralEnd.centralInductionObj r V) ⟶
    inductionObj p d :=
  inducedMap p d _ (CentralEnd.endCounit r V)

/-- On the representing families the comparison just restricts the test variable. -/
theorem comparison_eval (T : P.FullSubcategory) :
    (comparison p d r).f ▷ T.obj ≫ p.ev.app T = (r.ev V).app T.obj := by
  change lift p ((RelativeCenter.restrict P.ι).obj (CentralEnd.centralInductionObj r V))
    (CentralEnd.endCounit r V) ▷ T.obj ≫ p.ev.app T = _
  rw [lift_eval]
  exact CentralEnd.crossing_endCounit r (CentralEnd.centralInductionObj r V).2
    (CentralEnd.endCrossing_evaluation r V) T.obj

/-- After lifting the family, the universal property lifts the original map. -/
theorem comparison_factor {X : D} (f : X ⟶ p.obj) (b : tensorLeft X ⟶ tensorRight V)
    (hb : Functor.whiskerLeft P.ι b = homEquiv p _ f) :
    (r.homEquiv X V).symm b ≫ (comparison p d r).f = f := by
  apply (homEquiv p X).injective
  ext T
  rw [homEquiv_app, comp_whiskerRight, Category.assoc, comparison_eval,
    ← r.homEquiv_app, Equiv.apply_symm_apply, ← hb]
  rfl

/-- The component of the relative adjunction unit is monic, since it
splits after forgetting the relative half-braiding. -/
theorem mono_inducedMap (Z : RelativeCenter P.ι) (a : Presentation P Z.1) :
    Mono (inducedMap a d Z (𝟙 _)) := by
  apply (RelativeCenter.forget P.ι).mono_of_mono_map
  have hh : lift a Z (𝟙 Z.1) ≫ counit a = 𝟙 Z.1 := lift_counit a Z (𝟙 Z.1)
  refine ⟨?_⟩
  intro W f g e
  change f ≫ lift a Z (𝟙 Z.1) = g ≫ lift a Z (𝟙 Z.1) at e
  have he := congrArg (· ≫ counit a) e
  rw [Category.assoc, Category.assoc, hh] at he
  exact (Category.comp_id f).symm.trans (he.trans (Category.comp_id g))

end CatLib.RelativeEnd

namespace CatLib.RelativeEnd
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {D : Type*} [Category* D] [FiniteTensorCategory k D]
    {P : ObjectProperty D} (h : IsTensorSubcategory P)

/-- A projective presentation of the smaller end lifts to the ambient end. -/
theorem epi_comparison (V : D) (r : CentralEnd.Presentation D) :
    letI := h.isMonoidal
    Epi (comparison (finitePresentation k h V) (fun T => (h.dual T.property).1) r) := by
  let := h.isMonoidal
  let := h.finiteTensorCategory k
  let := h.isTensorFunctor_inclusion k
  let p := finitePresentation k h V
  let d : ∀ T : P.FullSubcategory, P (ᘁT.obj) := fun T => (h.dual T.property).1
  obtain ⟨Q⟩ := EnoughProjectives.presentation p.obj
  let := Q.projective
  let := Q.epi
  obtain ⟨b, hb⟩ := exists_extension k P.ι Q.p V (homEquiv p _ Q.f)
  apply (RelativeCenter.forget P.ι).epi_of_epi_map
  exact epi_of_epi_fac (comparison_factor p d r Q.f b hb)

include k in
/-- Restriction of central objects is dominant for a tensor subcategory. -/
theorem dominant_restrict :
    letI := h.isMonoidal
    IsDominant (RelativeCenter.restrict P.ι) := by
  let := h.isMonoidal
  let := h.finiteTensorCategory k
  let := h.isTensorFunctor_inclusion k
  choose E ev bij using fun V : D => CentralEnd.exists_end k V
  let r := CentralEnd.ofBijective E ev bij
  let d : ∀ T : P.FullSubcategory, P (ᘁT.obj) := fun T => (h.dual T.property).1
  intro Z
  let p := finitePresentation k h Z.1
  have sub : IsSubquotientOf Z (inductionObj p d) :=
    ⟨Z, inducedMap p d Z (𝟙 _), 𝟙 _, mono_inducedMap d Z p, inferInstance⟩
  exact ⟨CentralEnd.centralInductionObj r Z.1,
    sub.trans ⟨_, 𝟙 _, comparison p d r, inferInstance, epi_comparison k h Z.1 r⟩⟩

end CatLib.RelativeEnd

namespace CatLib.IsTensorSubcategory
open CategoryTheory FiniteTensorCategory

/-- EGNO 7.17.6. The index of any tensor subcategory of a finite tensor
category is an algebraic integer, in arbitrary characteristic. -/
theorem index_isIntegral (k : Type*) [Field k] [IsAlgClosed k] {D : Type*} [Category* D]
    [FiniteTensorCategory k D] {P : ObjectProperty D} (h : IsTensorSubcategory P) :
    letI := h.finiteTensorCategory k
    IsIntegral ℤ (globalFPDim k D / globalFPDim k P.FullSubcategory) := by
  let := h.isMonoidal
  let := h.finiteTensorCategory k
  let := h.isTensorFunctor_inclusion k
  exact RelativeCenter.dimensionRatio_isIntegral k P.ι (RelativeEnd.finiteAdjunction k h).2
    (RelativeEnd.inductionHomEquiv k h) (RelativeEnd.dominant_restrict k h)

end CatLib.IsTensorSubcategory
