/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 15:44:05 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.ModularOperators
public import CatLib.TensorCategory.Module.ActionEnd.SimpleEvaluation
public import CatLib.TensorCategory.Distinguished.BraidedRadford

/-! # Nondegeneracy of the copairing implies unimodularity -/

@[expose] public section
noncomputable section
namespace CatLib.AdjointEnd
open CategoryTheory MonoidalCategory Category ActionEnd TensorFunctor MonObj
attribute [local instance] regularLinearModuleCategory Abelian.hasFiniteBiproducts
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe v
variable (k : Type v) [Field k] (C : Type*) [Category.{v} C] [FiniteTensorCategory k C]
local notation "A" => obj k C
local notation "U" => right k C C
local notation "I" => identity k C C
local notation "π" => projection k C
local notation "B" => Mon.X (inducedUnitAlgebra (adj k C C))

variable [BraidedCategory C]
open BraidedCategory MonoidalLeftAction Limits
attribute [local instance 2000] RightRigidCategory.rightDual

omit [BraidedCategory C] in
theorem proj_zero {T : C} (f : T ⟶ A) (X : C) :
    f ≫ π X = 0 ↔ (operations k C C).eval f X = 0 := by
  rw [component,operations_eval]
  change tensorRightHomEquiv _ X (Xᘁ) X ((families k C T f).app X) = 0 ↔
    (families k C T f).app X = 0
  have z : tensorRightHomEquiv T X (Xᘁ) X 0 = 0 := by simp [tensorRightHomEquiv]
  exact ⟨fun h => (tensorRightHomEquiv _ _ _ _).injective (h.trans z.symm),fun h => h ▸ z⟩

variable {k C}

theorem link_trivial (X Y : C) (h : Centralizes (Xᘁ) Y) :
    link X Y = (λ_ (𝟙_ C)).inv ≫ (η_ X (Xᘁ) ⊗ₘ η_ Y (Yᘁ)) := by
  change (β_ (Xᘁ) Y).hom ≫ (β_ Y (Xᘁ)).hom = 𝟙 _ at h
  simp [link,middle,cross,h]

theorem right_ext (nd : Nondegenerate k C) {Z : C} {f g : A ⟶ Z}
    (e : ∀ X, Q k C ≫ (π X ⊗ₘ f) = Q k C ≫ (π X ⊗ₘ g)) : f = g := by
  obtain ⟨b,hb⟩ := nd
  have d : Q k C ≫ A ◁ f = Q k C ≫ A ◁ g := by
    apply (regular k C).ext_right
    intro X
    rw [assoc,assoc,← MonoidalCategory.tensorHom_def',← MonoidalCategory.tensorHom_def',e]
  let := b
  change η_ A A = Q k C at hb
  rw [← hb] at d
  have w := congrArg (tensorLeftHomEquiv (𝟙_ C) A A Z).symm d
  rw [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft,
    tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft,cancel_epi] at w
  exact w

theorem transparent_proj (nd : Nondegenerate k C) (Y : C) (tr : ∀ X, Centralizes Y X) :
    ∃ a, π Y = π (𝟙_ C) ≫ a := by
  let u := rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit
  let g := (𝟙_ C) ◁ u.hom ≫ (ρ_ (𝟙_ C)).hom
  have e : η_ (𝟙_ C) ((𝟙_ C)ᘁ) ≫ g = 𝟙 _ := by
    have y : η_ (𝟙_ C) ((𝟙_ C)ᘁ) ≫ (𝟙_ C) ◁ u.hom = (ρ_ (𝟙_ C)).inv :=
      rightDualIso_coevaluation (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit
    unfold g
    rw [← assoc,y,Iso.inv_hom_id]
  refine ⟨g ≫ η_ Y (Yᘁ),right_ext nd fun X => ?_⟩
  have h : Centralizes (Xᘁ) (𝟙_ C) := by simp [Centralizes,doubleBraiding]
  rw [Q_spec,link_trivial _ _ (tr _).symm,
    show (π X ⊗ₘ (π (𝟙_ C) ≫ g ≫ η_ Y (Yᘁ))) =
      (π X ⊗ₘ π (𝟙_ C)) ≫ (𝟙 _ ⊗ₘ (g ≫ η_ Y (Yᘁ))) by rw [tensorHom_comp_tensorHom,comp_id],
    ← assoc,Q_spec,link_trivial _ _ h,assoc,tensorHom_comp_tensorHom,comp_id,← assoc _ g,e,id_comp]

variable [IsAlgClosed k]

theorem transparent_simple (nd : Nondegenerate k C) (Y : C) [Simple Y]
    (tr : ∀ X, Centralizes Y X) : Nonempty (Y ≅ 𝟙_ C) := by
  let := RingCategory.simpleUnit (C := C) k
  let a := operations k C C
  have transfer {m n : C} (e : m ≅ n) : a.Below a m n := by
    intro T f z
    apply (cancel_epi ((actionLeft C T).map e.hom)).mp
    rw [comp_zero]
    exact (a.natural f _).trans (by rw [z,zero_comp])
  have b : a.Below a (𝟙_ C) Y := by
    intro T f z
    rw [← proj_zero] at z ⊢
    obtain ⟨t,ht⟩ := transparent_proj nd Y tr
    rw [ht,← assoc,z,zero_comp]
  apply SimpleClass.of_eq_iff.mp
  symm
  apply a.eq_of_below (operations_interpolate (regularExactModuleAction C))
  exact fun T f z => transfer (SimpleClass.repOfIso Y).symm T f
    (b T f (transfer (SimpleClass.repOfIso (𝟙_ C)) T f z))

/-- The distinguished object is transparent, hence is the unit. -/
theorem unimodular (nd : Nondegenerate k C) : IsUnimodularCategory C := by
  obtain ⟨D, hD⟩ := exists_distinguishedObject k C
  let := hD.1
  obtain ⟨i⟩ := transparent_simple nd D (Radford.distinguished_centralizes k hD)
  obtain ⟨s, Z, p, q, hp, hq⟩ := hD
  let := hq.projective
  let := hq.epi
  let := RingCategory.simpleUnit (C := C) k
  exact ⟨inferInstance, Z, p, q ≫ i.hom, hp, isProjectiveCover_of_indecomposable k (hq.indecomposable k) _⟩

end CatLib.AdjointEnd
