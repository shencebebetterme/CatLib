/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 16:34:13 +08:00
-/
module

public import CatLib.FusionCategory.Center.LagrangianRank
public import CatLib.FusionCategory.Pointed.NormalizedPresentation
public import CatLib.TensorCategory.Condensation.ReverseLocal
public import CatLib.FusionCategory.NondegenerateImage

/-! # Recovering a twisted graded center from a Lagrangian algebra

If dim End_D(L) ≥ FPdim(L), the module category is pointed. Central
induction with the negative tensor product gives D ≃ᵇʳ Z(Vec_K^η).
Under this equivalence the multiplicity of the degree-one line in the
image of L is dim End_D(L), by the free-forgetful adjunction.
-/

@[expose] public section
noncomputable section
namespace CatLib.CentralCondensation
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
variable {D : Type*} [Category.{0} D] [FusionCategory ℂ D] [BraidedCategory D]
    (L : D) [MonObj L] [IsCommMonObj L] (lag : IsLagrangianAlgebra ℂ L)
    (nd : IsMugerNondegenerate D)

/-- The unit multiplicity of the free module on X equals dim Hom_D(X,L). -/
theorem induction_unitMultiplicity [LeftRigidCategory (RightModules L)] (X : D) :
    Module.finrank ℂ (((induction L).obj X).1 ⟶ 𝟙_ (RightModules L)) =
      Module.finrank ℂ (X ⟶ L) := by
  let e := (inductionForgetIso L).app X
  let H := adjointHomLinearEquiv ℂ (rightModuleMonad L).adj X (𝟙_ (RightModules L))
  exact (Linear.homCongr ℂ e (Iso.refl _)).finrank_eq.trans H.finrank_eq.symm

include lag nd in
/-- A Lagrangian with maximal endomorphism dimension presents the ambient
category as a twisted graded center. The chosen equivalence remembers L. -/
theorem exists_pointedCenter_with_multiplicities
    (ge : fusionFPDim ℂ L ≤ (Module.finrank ℂ (L ⟶ L) : ℝ)) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (ω : G → G → G → ℂˣ)
      (h : IsAssociatorCocycle ω) (_ : IsNormalizedAssociator ω)
      (E : LinearBraidedEquivalence ℂ D (Center (TwistedGradedVec ω h))),
      fusionFPDim ℂ L = (Fintype.card G : ℝ) ∧
      ∀ X : D, Module.finrank ℂ ((E.equiv.functor.obj X).1 ⟶ 𝟙_ (TwistedGradedVec ω h)) =
        Module.finrank ℂ (X ⟶ L) := by
  let original : BraidedCategory D := inferInstance
  let comm := RightModules.commutative_reverse L
  let nr := nondegenerate_reverse nd
  let := reverseBraiding D
  let := comm
  have rev : IsLagrangianAlgebra ℂ L := ⟨⟨⟨comm,lag.1.1.2⟩,lag.1.2⟩,lag.2⟩
  let := RightModules.rigid ℂ L rev.1.1.2
  let := RightModules.fusion ℂ L rev.1
  let := PointedFusionCategory.ofExisting ℂ (RightModules L) (pointed_of_end_finrank L rev nr ge)
  obtain ⟨G,g,fin,ω,h,n,F,lin,⟨mon⟩,dim⟩ :=
    PointedFusionCategory.exists_normalizedPresentation (C := RightModules L) ℂ
  let J := induction L
  let : J.IsEquivalence := lagrangian_induction ℂ L rev nr
  let br := inductionBraided L
  let T := braidedEquivalence (k := ℂ) F
  let E := J.asEquivalence.trans T.equiv
  let braiding := @Functor.Braided.instComp _ _ _ original _ _ _ _ _ _ _ _
    J T.equiv.functor br T.braided
  let add : J.Additive := inductionAdditive ℂ L
  let scalar : J.Linear ℂ := inductionLinear ℂ L
  let equiv := @LinearBraidedEquivalence.mk ℂ _ D (Center (TwistedGradedVec ω h))
    _ _ _ _ original _ _ _ _ _ E braiding (inferInstanceAs (J ⋙ T.equiv.functor).Additive)
    (inferInstanceAs ((J ⋙ T.equiv.functor).Linear ℂ))
  refine ⟨G,g,fin,ω,h,n,equiv,?_,?_⟩
  · exact ((isLagrangianAlgebra_iff_module_dimension ℂ L rev.1).mp rev).symm.trans dim
  · exact fun X => (unitMultiplicity_map ℂ F (J.obj X)).trans (induction_unitMultiplicity L X)

include lag nd in
/-- A Lagrangian with maximal endomorphism dimension presents the ambient
category as a twisted graded center. The chosen equivalence remembers L. -/
theorem exists_pointedCenter
    (ge : fusionFPDim ℂ L ≤ (Module.finrank ℂ (L ⟶ L) : ℝ)) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (ω : G → G → G → ℂˣ)
      (h : IsAssociatorCocycle ω) (_ : IsNormalizedAssociator ω)
      (E : LinearBraidedEquivalence ℂ D (Center (TwistedGradedVec ω h))),
      fusionFPDim ℂ L = (Fintype.card G : ℝ) ∧
      Module.finrank ℂ ((E.equiv.functor.obj L).1 ⟶ 𝟙_ (TwistedGradedVec ω h)) =
        Module.finrank ℂ (L ⟶ L) := by
  obtain ⟨G,g,t,ω,h,n,E,d,m⟩ := exists_pointedCenter_with_multiplicities L lag nd ge
  exact ⟨G,g,t,ω,h,n,E,d,m L⟩

end CatLib.CentralCondensation
