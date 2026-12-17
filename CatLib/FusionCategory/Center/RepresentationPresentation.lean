/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:57:42 +08:00
-/
module

public import CatLib.FusionCategory.Center.LagrangianAction
public import CatLib.FusionCategory.Witt.LagrangianFunctions
public import CatLib.FusionCategory.Pointed.TwistRigidity
public import CatLib.Models.GradedVec.Twist.DoubleSubcategory

/-! # Center presentations preserving a specified Lagrangian copy of Rep(G) -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter TwistedGradedVec FiniteGroupRepresentations
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center FusionCategory.center
  TwistedGradedVec.braidedFusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
variable {G : Type} [Group G] [Fintype G]

namespace Deequivariantization
variable {D : Type*} [Category.{0} D] [BraidedFusionCategory ℂ D]
    (F : FDRep ℂ G ⥤ D) [F.Braided] [F.Additive] [IsTensorFunctor ℂ F] [F.Full]

omit [F.Full] in
theorem functions_faithful :
    Function.Injective fun g => ((F.mapMon.mapEnd (functionAlgebra ℂ G)
      (rightTranslation ℂ G g)).asHom.hom) := by
  intro a b e
  have r : (rightTranslation ℂ G a).asHom.hom = (rightTranslation ℂ G b).asHom.hom :=
    F.map_injective e
  let f : G → ℂ := fun x => if a = x then 1 else 0
  have w := congrArg (fun p : functions ℂ G ⟶ functions ℂ G =>
    (p.hom.hom.hom f : G → ℂ) 1) r
  change f (1*a) = f (1*b) at w
  by_contra ne
  simp [f,ne] at w

/-- A simple belongs to the image exactly when it occurs in the
transported regular representation. -/
theorem simple_image_iff_functions (X : D) [Simple X] :
    F.essImage X ↔ 0 < Module.finrank ℂ (X ⟶ (algebra F).X) := by
  let := FiniteGroupRepresentations.symmetricFusionStructure ℂ G
  let ff := Functor.FullyFaithful.ofFullyFaithful F
  constructor
  · rintro ⟨V,⟨e⟩⟩
    have pos := fusionFPDim_pos_of_nonzero ℂ X (Simple.not_isZero X)
    rw [← fusionFPDim_iso ℂ e, fusionFPDim_map ℂ F (fun A B => (Functor.Monoidal.μIso F A B).symm)
      (Functor.Monoidal.εIso F).symm, fusionFPDim_eq_finrank] at pos
    let j := LinearEquiv.ofBijective (F.mapLinearMap ℂ (X := functions ℂ G) (Y := V))
      (ff.map_bijective _ _)
    rw [simple_hom_finrank_swap ℂ X,← (Linear.homCongr ℂ (Iso.refl _) e).finrank_eq]
    change 0 < Module.finrank ℂ (F.obj (functions ℂ G) ⟶ F.obj V)
    rw [← j.finrank_eq,(functionsHomEquiv ℂ G V).finrank_eq]
    exact_mod_cast pos
  · intro w
    obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp w
    exact FusionImage.constituent ℂ F ff (X := functions ℂ G) f hf

theorem marked_presentation (nd : IsMugerNondegenerate D) (lag : IsLagrangianEmbedding ℂ D F) :
    ∃ (ω : G → G → G → ℂˣ) (h : IsAssociatorCocycle ω)
      (E : LinearBraidedEquivalence ℂ D (Center (TwistedGradedVec ω h))),
      ∀ (X : D) [Simple X], F.essImage X ↔
        0 < Module.finrank ℂ ((E.equiv.functor.obj X).1 ⟶ 𝟙_ (TwistedGradedVec ω h)) := by
  let := FiniteGroupRepresentations.symmetricFusionStructure ℂ G
  have dim : fusionFPDim ℂ (algebra F).X = (Nat.card G : ℝ) := by
    change fusionFPDim ℂ (F.obj (functions ℂ G)) = _
    let b : Module.Basis G ℂ (functions ℂ G) := Pi.basisFun ℂ G
    rw [fusionFPDim_map ℂ F (fun X Y => (Functor.Monoidal.μIso F X Y).symm)
      (Functor.Monoidal.εIso F).symm, fusionFPDim_eq_finrank,Module.finrank_eq_nat_card_basis b]
  let ρ := (F.mapMon.mapEnd (functionAlgebra ℂ G)).comp (rightTranslation ℂ G)
  obtain ⟨ω,h,E,_,_,m⟩ := HasIndependentAction.exists_marked_center ρ
    (functions_faithful F) (representationAlgebra_lagrangian F nd lag) nd dim
    (representationAlgebra_rank F).le
  exact ⟨ω,h,E,fun X _ => by rw [m]; exact simple_image_iff_functions F X⟩

end Deequivariantization

local notation "V" => Untwisted ℂ G

/-- The equivalence in Remark 7.5 can be chosen so that membership
of simples in the given copy of Rep(G) is tested on the underlying unit. -/
theorem marked_untwisted_center
    (F : FDRep ℂ G ⥤ Center (Untwisted ℂ G))
    [F.Braided] [F.Additive] [IsTensorFunctor ℂ F] [F.Full]
    (lag : IsLagrangianEmbedding ℂ (Center V) F) :
    ∃ E : LinearBraidedEquivalence ℂ (Center V) (Center V),
      ∀ (X : Center V) [Simple X], F.essImage X ↔
        0 < Module.finrank ℂ ((E.equiv.functor.obj X).1 ⟶ 𝟙_ V) := by
  obtain ⟨ω,h,E,t⟩ := Deequivariantization.marked_presentation F
    (isMugerNondegenerate_center ℂ) lag
  obtain ⟨A,⟨m⟩,lin⟩ := equivalent_of_morita_untwisted E.moritaOfCenters
  refine ⟨E.trans (braidedEquivalence A),fun X _ => ?_⟩
  exact (t X).trans (by rw [← unitMultiplicity_map ℂ A (E.equiv.functor.obj X)]; rfl)

end CatLib
