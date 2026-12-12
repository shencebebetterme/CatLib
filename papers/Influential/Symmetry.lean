module

public import CatLib.FusionCategory.Pointed.GroupTheoreticalPresentation
public import CatLib.FusionCategory.Pointed.ModuleCosets
public import CatLib.Models.GradedVec.Twist.DoubleRepresentationGroup
public import CatLib.Models.GradedVec.Twist.DoubleTMatrix
public import CatLib.Models.GradedVec.Twist.DoubleVerlinde
public import CatLib.TensorCategory.Equivariantization.StabilizerIrreducible
public import CatLib.TensorCategory.Equivariantization.MultiplicityDimension
public import CatLib.TensorCategory.Crossed.TannakianRecovery
public import CatLib.TensorCategory.Crossed.ModularGauging

/-! # Papers 58–64. Finite symmetry, twisted doubles and gauging

See `Symmetry.md` for the editions, conventions and scope. Here `C₁` denotes
the neutral component and `Cᴳ` denotes equivariant objects. Right modules
are used for the twisted double and for algebras in graded spaces.
-/

open CatLib

/-! ## 58. Ostrik. Module categories over the Drinfeld double of a finite group -/

-- Example 2.1 and §3. A stabilizer and its cochain give the subgroup
-- algebra. The corresponding dual is a category of internal bimodules.
#check TwistedGradedVec.exists_twistedSubgroupModuleEquivalence
#check GradedVec.SubgroupAlgebra.semisimple_indecomposable
#check TwistedGradedVec.cosetSimpleEquiv
#check IsGroupTheoreticalFusion.exists_bimodulePresentation

/-! ## 59. Willerton. The twisted Drinfeld double via gerbes and finite groupoids -/

-- Theorem 19. The representation group splits over conjugacy classes.
-- Its basis consists of inductions from projective centralizer simples.
#check TwistedDouble.simpleClassification
#check TwistedDouble.fpDim_simpleModule
#check TwistedDouble.representationGroup
#check TwistedDouble.representationGroup_simple

/-! ## 60. Coste–Gannon–Ruelle. Finite Group Modular Data -/

-- Equations (5.23)–(5.24), in the positive Hopf link convention.
-- Induced characters compute the categorical matrices and fusion rules.
#check TwistedGradedVec.hopfLink_eq_sum
#check TwistedDouble.normalizedS_label
#check TwistedDouble.twistScalar_label
#check TwistedDouble.fusionMultiplicity_label

/-! ## 61. Burciu–Natale. Fusion rules of equivariantizations -/

-- Proposition 2.1 and Corollaries 2.2, 2.13. A simple equivariant object
-- restricts to a single orbit with constant multiplicity. The multiplicity
-- space is irreducible for the stabilizer extension, with scalar weight one.
#check EquivariantObject.semisimple_obj_of_simple
#check EquivariantObject.exists_nonzero_iff_orbit
#check EquivariantObject.finrank_hom_act_obj
#check CategoricalGroupAction.StabilizerLift.groupExtension_central
#check CategoricalGroupAction.StabilizerLift.multiplicityRepresentation_scalar
#check CategoricalGroupAction.StabilizerLift.multiplicityRepresentation_irreducible
#check EquivariantObject.compositionFPDim_simple

/-! ## 62. Müger. Galois extensions and braided crossed G-categories -/

-- Theorem 3.20. The Galois algebra is the image of the function algebra
-- in the given Tannakian subcategory. Twisted locality gives the grading.
#check GaloisAlgebra.existsUnique_twistedLocal
#check Deequivariantization.recovery
#check Deequivariantization.exists_crossed_recovery

/-! ## 63. Kirillov Jr. On G-equivariant modular categories -/

-- Theorems 3.9 and 3.11. The crossed braiding followed by equivariance
-- gives the orbifold braiding. Orbit induction is both adjoints to restriction.
#check CrossedBraiding.gaugedFusion
#check CrossedBraiding.gauging_hom
#check EquivariantObject.inductionAdjunction
#check EquivariantObject.coinductionAdjunction
-- Modular test for the ordinary categories of §10 with supplied ribbons.
#check CrossedBraiding.gauging_modular_iff

/-! ## 64. Cui–Galindo–Plavnik–Wang. On Gauging Symmetry of Modular Categories -/

-- Theorem 2(2)–(3). For a faithful grading, `FPdim(Cᴳ) = |G|² FPdim(C₁)`.
-- Both sides are weakly integral simultaneously.
#check EquivariantObject.globalFPDim
#check FusionGrading.faithful_iff_equivariant_globalFPDim
#check FusionGrading.equivariant_weaklyIntegral_iff
