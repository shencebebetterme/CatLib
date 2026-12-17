/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:16:23 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.MarkedProductData
public import CatLib.FusionCategory.Sphericalization.MarkedProductLine
public import CatLib.FusionCategory.Sphericalization.MarkedProductGrading
public import CatLib.FusionCategory.Deligne.CenterLinear
public import CatLib.FusionCategory.Deligne.CenterMatrix
public import CatLib.FusionCategory.Frobenius.DeligneSpherical
public import CatLib.Models.GradedVec.Twist.DoubleRibbon

/-! # Adjoining a group of degrees to the sphericalization

Take the Deligne product of the balanced cover and the untwisted category
of graded vector spaces. Its central involution is the exterior product
of the sign with the line supported at the chosen central degree.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedCover
open CategoryTheory MonoidalCategory DeligneTensorProduct FusionCenter Frobenius
open IntrinsicSphericalization TwistedGradedVec
open scoped Classical CatLib.BalancedCover.Cover
attribute [local instance] fusionProductCategory productBraiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

section Lines
variable (Γ : Type) [Group Γ] [Finite Γ]
local notation "L" => degreeClasses (trivialCocycle Γ)
local notation "U" => semisimpleUniversalGrading ℂ (Vec Γ)

/-- The class labelled by `g` is represented by the line of that degree. -/
def degreeLineIso (g : Γ) : (L g).rep ≅ degreeLine Γ g :=
  SimpleClass.repOfIso (GradedVec.line ℂ g)

/-- The grading on the pointed category by the supporting degree. -/
def vecGrading : SemisimpleGrading ℂ (Vec Γ) Γ where
  degree := (L).symm
  mul_degree i j l hn := by
    obtain ⟨a, rfl⟩ := (L).surjective i
    obtain ⟨b, rfl⟩ := (L).surjective j
    obtain ⟨c, rfl⟩ := (L).surjective l
    let t : degreeLine Γ a ⊗ degreeLine Γ b ≅ degreeLine Γ (a * b) :=
      GradedVec.lineTensorIso ℂ a b
    let e := (degreeLineIso Γ a ⊗ᵢ degreeLineIso Γ b) ≪≫ t ≪≫ (degreeLineIso Γ (a * b)).symm
    rw [coeff_ne_zero_iff_multiplicity, fusionMultiplicity,
      (Linear.homCongr ℂ (Iso.refl (L c).rep) e).finrank_eq, simpleClass_hom_finrank] at hn
    simpa using hn

theorem vecGrading_lift (g : Γ) : (vecGrading Γ).lift _ ((U).degree (L g)) = g :=
  ((vecGrading Γ).lift_degree _ _).trans ((L).symm_apply_apply g)

/-- The universal group of graded vector spaces is the given group. -/
def vecGradingEquiv : semisimpleUniversalGradingGroup ℂ (Vec Γ) ≃* Γ :=
  MulEquiv.ofBijective ((vecGrading Γ).lift _) (by
    refine ⟨?_, fun g => ⟨_, vecGrading_lift Γ g⟩⟩
    intro x y h
    have surj := (semisimpleUniversalGrading_faithful ℂ
      (IsMultifusionCategory.semisimple (C := Vec Γ) ℂ)).comp (L).surjective
    obtain ⟨a, rfl⟩ := surj x
    obtain ⟨b, rfl⟩ := surj y
    simp only [Function.comp_apply, vecGrading_lift] at h
    rw [h])

end Lines

private theorem map_self_braiding {M N : Type*} [Category* M] [Category* N]
    [MonoidalCategory M] [MonoidalCategory N] [BraidedCategory M] [BraidedCategory N]
    (F : M ⥤ N) [F.Braided] (X : M) (s : (β_ X X).hom = 𝟙 _) :
    (β_ (F.obj X) (F.obj X)).hom = 𝟙 _ := by
  have h := Functor.LaxBraided.braided (F := F) X X
  rw [s, F.map_id, Category.comp_id] at h
  apply (cancel_mono (Functor.LaxMonoidal.μ F X X)).mp
  exact h.symm.trans (Category.id_comp _).symm

section Product
variable (C : Type 1) [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (Γ : Type) [Group Γ] [Finite Γ] (c : Γ) (cent : ∀ g, Commute c g)
local notation "A" => Cover C
local notation "D" => Vec Γ
local notation "Q" => FusionProduct ℂ A D
local notation "F" => ofFusion ℂ A D
local notation "J" => purePairs ℂ A D
local notation "Z" => LinearTensorProduct.centerExterior ℂ A D ⋙
  AdditiveEnvelope.centerEmbedding (LinearTensorProduct ℂ A D)
local notation "X" => centralSign C
local notation "Y" => centralLine c cent
local notation "i₀" => simpleClasses C (true, fusionUnitClass ℂ)
local notation "j₀" => degreeClasses (trivialCocycle Γ) c

/-- The central object before condensation. -/
def diagonalSign : Center Q := (Z).obj (X,Y)

def diagonalSign_square (hc : c ^ 2 = 1) :
    diagonalSign C Γ c cent ⊗ diagonalSign C Γ c cent ≅ 𝟙_ (Center Q) :=
  Functor.Monoidal.μIso (Z) (X,Y) (X,Y) ≪≫
    (Z).mapIso ((centralSign_square C).prod (centralLine_square c cent hc)) ≪≫
    (Functor.Monoidal.εIso (Z)).symm

omit [Finite Γ] in
theorem diagonalSign_self :
    (β_ (diagonalSign C Γ c cent) (diagonalSign C Γ c cent)).hom = 𝟙 _ := by
  have sx : (β_ X X).hom = 𝟙 _ := by
    apply Center.ext
    apply Subtype.ext
    change (λ_ (𝟙_ C)).hom ≫ (ρ_ (𝟙_ C)).inv = 𝟙 _
    monoidal
  have s : (β_ (X,Y) (X,Y)).hom = 𝟙 _ := Prod.ext sx (centralLine_self c cent)
  exact map_self_braiding (Z) (X,Y) s

def diagonalSignIso :
    (pairClasses ℂ A D (i₀,j₀)).rep ≅ (diagonalSign C Γ c cent).1 :=
  pairClassesRepIso ℂ A D i₀ j₀ ≪≫
    Functor.Monoidal.μIso (J) ((i₀).rep, 𝟙_ D) (𝟙_ A, (j₀).rep) ≪≫
    (J).mapIso (((ρ_ (i₀).rep) ≪≫ signRepIso C).prod ((λ_ (j₀).rep) ≪≫ degreeLineIso Γ c))

theorem diagonalSign_dimension [Fintype Γ] :
    pivotalDimension ℂ (productPivotal ℂ (F) (coverPivotal C)
      (normalizedPivot (trivialCocycle Γ))) (diagonalSign C Γ c cent).1 = -1 := by
  let t := productPivotal ℂ (F) (coverPivotal C) (normalizedPivot (trivialCocycle Γ))
  let e := (ofFusionExteriorIso ℂ A D).app (signObject C, degreeLine Γ c)
  have : Simple (degreeLine Γ c) := inferInstanceAs (Simple (GradedVec.line ℂ c))
  refine (congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := Q)).symm
    (pivotalDimension_iso t e)).symm.trans ?_
  exact (pivotalDimension_product ℂ (F) (coverPivotal C) (normalizedPivot (trivialCocycle Γ))
    (signObject C) (degreeLine Γ c)).trans
      (by rw [signObject_dimension, normalizedPivot_simple, mul_one])

theorem markedProduct_card :
    Nat.card (SimpleClass Q) = 2 * Nat.card Γ * Nat.card (SimpleClass C) := by
  rw [← Nat.card_congr (pairClasses ℂ A D), Nat.card_prod,
    ← Nat.card_congr (simpleClasses C), Nat.card_prod,
    ← Nat.card_congr (degreeClasses (trivialCocycle Γ)), Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, mul_right_comm]

/-- The spherical Deligne product equipped with its central negative sign,
including its rank and marked degree in the universal grading group. -/
def markedProduct (hc : c ^ 2 = 1) (cent : ∀ g, Commute c g) : MarkedProduct C Γ c := by
  let := Fintype.ofFinite Γ
  let q := normalizedPivot (trivialCocycle Γ)
  exact {
    T := Q
    p := productPivotal ℂ (F) (coverPivotal C) q
    spherical := productPivotal_spherical ℂ (F) (coverPivotal C) q
      (coverPivotal_spherical C) (normalizedPivot_spherical _)
    b := diagonalSign C Γ c cent
    square := diagonalSign_square C Γ c cent hc
    self := diagonalSign_self C Γ c cent
    dim := diagonalSign_dimension C Γ c cent
    label := pairClasses ℂ A D (i₀,j₀)
    repIso := diagonalSignIso C Γ c cent
    card := markedProduct_card C Γ
    e := (universalGradingProduct ℂ A D).trans
      ((MulEquiv.refl _).prodCongr (vecGradingEquiv Γ))
    mark := by
      rw [MulEquiv.trans_apply, universalGradingProduct_degree]
      exact Prod.ext rfl (vecGrading_lift Γ c) }

end Product
end CatLib.BalancedCover
