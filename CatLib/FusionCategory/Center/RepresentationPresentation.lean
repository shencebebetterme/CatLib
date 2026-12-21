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
variable {𝕜 : Type} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜]
variable {G : Type} [Group G] [Fintype G]

namespace Deequivariantization
variable {D : Type*} [Category.{0} D] [BraidedFusionCategory 𝕜 D]
    (F : FDRep 𝕜 G ⥤ D) [F.Braided] [F.Additive] [IsTensorFunctor 𝕜 F] [F.Full]

omit [F.Full] [IsAlgClosed 𝕜] in
theorem functions_faithful :
    Function.Injective fun g => ((F.mapMon.mapEnd (functionAlgebra 𝕜 G)
      (rightTranslation 𝕜 G g)).asHom.hom) := by
  intro a b e
  have r : (rightTranslation 𝕜 G a).asHom.hom = (rightTranslation 𝕜 G b).asHom.hom :=
    F.map_injective e
  let f : G → 𝕜 := fun x => if a = x then 1 else 0
  have w := congrArg (fun p : functions 𝕜 G ⟶ functions 𝕜 G =>
    (p.hom.hom.hom f : G → 𝕜) 1) r
  change f (1*a) = f (1*b) at w
  by_contra ne
  simp [f,ne] at w

/-- A simple belongs to the image exactly when it occurs in the
transported regular representation. -/
theorem simple_image_iff_functions (X : D) [Simple X] :
    F.essImage X ↔ 0 < Module.finrank 𝕜 (X ⟶ (algebra F).X) := by
  let := FiniteGroupRepresentations.symmetricFusionStructure 𝕜 G
  let ff := Functor.FullyFaithful.ofFullyFaithful F
  constructor
  · rintro ⟨V,⟨e⟩⟩
    have pos := fusionFPDim_pos_of_nonzero 𝕜 X (Simple.not_isZero X)
    rw [← fusionFPDim_iso 𝕜 e, fusionFPDim_map 𝕜 F (fun A B => (Functor.Monoidal.μIso F A B).symm)
      (Functor.Monoidal.εIso F).symm, fusionFPDim_eq_finrank] at pos
    let j := LinearEquiv.ofBijective (F.mapLinearMap 𝕜 (X := functions 𝕜 G) (Y := V))
      (ff.map_bijective _ _)
    rw [simple_hom_finrank_swap 𝕜 X,← (Linear.homCongr 𝕜 (Iso.refl _) e).finrank_eq]
    change 0 < Module.finrank 𝕜 (F.obj (functions 𝕜 G) ⟶ F.obj V)
    rw [← j.finrank_eq,(functionsHomEquiv 𝕜 G V).finrank_eq]
    exact_mod_cast pos
  · intro w
    obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp w
    exact FusionImage.constituent 𝕜 F ff (X := functions 𝕜 G) f hf

theorem marked_presentation (nd : IsMugerNondegenerate D) (lag : IsLagrangianEmbedding 𝕜 D F) :
    ∃ (ω : G → G → G → 𝕜ˣ) (h : IsAssociatorCocycle ω)
      (E : LinearBraidedEquivalence 𝕜 D (Center (TwistedGradedVec ω h))),
      ∀ (X : D) [Simple X], F.essImage X ↔
        0 < Module.finrank 𝕜 ((E.equiv.functor.obj X).1 ⟶ 𝟙_ (TwistedGradedVec ω h)) := by
  let := FiniteGroupRepresentations.symmetricFusionStructure 𝕜 G
  have dim : fusionFPDim 𝕜 (algebra F).X = (Nat.card G : ℝ) := by
    change fusionFPDim 𝕜 (F.obj (functions 𝕜 G)) = _
    let b : Module.Basis G 𝕜 (functions 𝕜 G) := Pi.basisFun 𝕜 G
    rw [fusionFPDim_map 𝕜 F (fun X Y => (Functor.Monoidal.μIso F X Y).symm)
      (Functor.Monoidal.εIso F).symm, fusionFPDim_eq_finrank,Module.finrank_eq_nat_card_basis b]
  let ρ := (F.mapMon.mapEnd (functionAlgebra 𝕜 G)).comp (rightTranslation 𝕜 G)
  obtain ⟨ω,h,E,_,m⟩ := HasIndependentAction.exists_marked_center_over ρ
    (functions_faithful F) (representationAlgebra_lagrangian F nd lag) nd dim
    (representationAlgebra_rank F).le
  exact ⟨ω,h,E,fun X _ => by rw [m]; exact simple_image_iff_functions F X⟩

end Deequivariantization

local notation "V" => Untwisted 𝕜 G

/-- The equivalence in Remark 7.5 can be chosen so that membership
of simples in the given copy of Rep(G) is tested on the underlying unit. -/
theorem marked_untwisted_center
    (F : FDRep 𝕜 G ⥤ Center (Untwisted 𝕜 G))
    [F.Braided] [F.Additive] [IsTensorFunctor 𝕜 F] [F.Full]
    (lag : IsLagrangianEmbedding 𝕜 (Center V) F) :
    ∃ E : LinearBraidedEquivalence 𝕜 (Center V) (Center V),
      ∀ (X : Center V) [Simple X], F.essImage X ↔
        0 < Module.finrank 𝕜 ((E.equiv.functor.obj X).1 ⟶ 𝟙_ V) := by
  obtain ⟨ω,h,E,t⟩ := Deequivariantization.marked_presentation F
    (isMugerNondegenerate_center 𝕜) lag
  obtain ⟨A,⟨m⟩,lin⟩ := equivalent_of_morita_untwisted E.moritaOfCenters
  refine ⟨E.trans (braidedEquivalence A),fun X _ => ?_⟩
  exact (t X).trans (by rw [← unitMultiplicity_map 𝕜 A (E.equiv.functor.obj X)]; rfl)

end CatLib
