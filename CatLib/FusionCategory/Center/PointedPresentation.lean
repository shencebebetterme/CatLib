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
variable {𝕜 : Type} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜]
variable {D : Type*} [Category.{0} D] [FusionCategory 𝕜 D] [BraidedCategory D]
    (L : D) [MonObj L] [IsCommMonObj L] (lag : IsLagrangianAlgebra 𝕜 L)
    (nd : IsMugerNondegenerate D)

omit [IsAlgClosed 𝕜] [CharZero 𝕜] in
/-- The unit multiplicity of the free module on X equals dim Hom_D(X,L). -/
theorem induction_unitMultiplicity [LeftRigidCategory (RightModules L)] (X : D) :
    Module.finrank 𝕜 (((induction L).obj X).1 ⟶ 𝟙_ (RightModules L)) =
      Module.finrank 𝕜 (X ⟶ L) := by
  let e := (inductionForgetIso L).app X
  let H := adjointHomLinearEquiv 𝕜 (rightModuleMonad L).adj X (𝟙_ (RightModules L))
  exact (Linear.homCongr 𝕜 e (Iso.refl _)).finrank_eq.trans H.finrank_eq.symm

include lag nd in
/-- A Lagrangian with maximal endomorphism dimension presents the ambient
category as a twisted graded center. The chosen equivalence remembers L. -/
theorem exists_pointedCenter_with_multiplicities
    (ge : fusionFPDim 𝕜 L ≤ (Module.finrank 𝕜 (L ⟶ L) : ℝ)) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (ω : G → G → G → 𝕜ˣ)
      (h : IsAssociatorCocycle ω) (_ : IsNormalizedAssociator ω)
      (E : LinearBraidedEquivalence 𝕜 D (Center (TwistedGradedVec ω h))),
      fusionFPDim 𝕜 L = (Fintype.card G : ℝ) ∧
      ∀ X : D, Module.finrank 𝕜 ((E.equiv.functor.obj X).1 ⟶ 𝟙_ (TwistedGradedVec ω h)) =
        Module.finrank 𝕜 (X ⟶ L) := by
  let original : BraidedCategory D := inferInstance
  let comm := RightModules.commutative_reverse L
  let nr := nondegenerate_reverse nd
  let := reverseBraiding D
  let := comm
  have rev : IsLagrangianAlgebra 𝕜 L := ⟨⟨⟨comm,lag.1.1.2⟩,lag.1.2⟩,lag.2⟩
  let := RightModules.rigid 𝕜 L rev.1.1.2
  let := RightModules.fusion 𝕜 L rev.1
  let := PointedFusionCategory.ofExisting 𝕜 (RightModules L) (pointed_of_end_finrank L rev nr ge)
  obtain ⟨G,g,fin,ω,h,n,F,lin,⟨mon⟩,dim⟩ :=
    PointedFusionCategory.exists_normalizedPresentation (C := RightModules L) 𝕜
  let J := induction L
  let : J.IsEquivalence := lagrangian_induction 𝕜 L rev nr
  let br := inductionBraided L
  let T := braidedEquivalence (k := 𝕜) F
  let E := J.asEquivalence.trans T.equiv
  let braiding := @Functor.Braided.instComp _ _ _ original _ _ _ _ _ _ _ _
    J T.equiv.functor br T.braided
  let add : J.Additive := inductionAdditive 𝕜 L
  let scalar : J.Linear 𝕜 := inductionLinear 𝕜 L
  let equiv := @LinearBraidedEquivalence.mk 𝕜 _ D (Center (TwistedGradedVec ω h))
    _ _ _ _ original _ _ _ _ _ E braiding (inferInstanceAs (J ⋙ T.equiv.functor).Additive)
    (inferInstanceAs ((J ⋙ T.equiv.functor).Linear 𝕜))
  refine ⟨G,g,fin,ω,h,n,equiv,?_,?_⟩
  · exact ((isLagrangianAlgebra_iff_module_dimension 𝕜 L rev.1).mp rev).symm.trans dim
  · exact fun X => (unitMultiplicity_map 𝕜 F (J.obj X)).trans (induction_unitMultiplicity L X)

include lag nd in
/-- A Lagrangian with maximal endomorphism dimension presents the ambient
category as a twisted graded center. The chosen equivalence remembers L. -/
theorem exists_pointedCenter
    (ge : fusionFPDim 𝕜 L ≤ (Module.finrank 𝕜 (L ⟶ L) : ℝ)) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (ω : G → G → G → 𝕜ˣ)
      (h : IsAssociatorCocycle ω) (_ : IsNormalizedAssociator ω)
      (E : LinearBraidedEquivalence 𝕜 D (Center (TwistedGradedVec ω h))),
      fusionFPDim 𝕜 L = (Fintype.card G : ℝ) ∧
      Module.finrank 𝕜 ((E.equiv.functor.obj L).1 ⟶ 𝟙_ (TwistedGradedVec ω h)) =
        Module.finrank 𝕜 (L ⟶ L) := by
  obtain ⟨G,g,t,ω,h,n,E,d,m⟩ := exists_pointedCenter_with_multiplicities L lag nd ge
  exact ⟨G,g,t,ω,h,n,E,d,m L⟩

end CatLib.CentralCondensation
