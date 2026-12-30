/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 19:53:38 +08:00
-/
module

public import CatLib.FusionCategory.BraidedResize
public import CatLib.FusionCategory.CentralizerTransport
public import CatLib.FusionCategory.Grading.TensorSupport
public import CatLib.TensorCategory.Braided.CentralizerDimension
public import CatLib.FusionCategory.Center.SubcategoryTest
public import CatLib.FusionCategory.Center.RelativePairs
public import CatLib.FusionCategory.Center.NondegeneratePairs
public import CatLib.FusionCategory.Center.MugerNondegenerate
public import CatLib.FusionCategory.Center.Subcategory
public import CatLib.FusionCategory.SubcategoryJoin

/-! # Double centralization in a braided fusion category

The finite tensor category theorem applies to the full tensor
subcategory on a closed set of simples. A change of universes commutes
with centralizers and joins. The resulting formula works also when
the center of the ambient category is not semisimple.

The support projector gives a direct test using the central induction
of the unit for the relative unit maps between pairs of simple lifts.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]

theorem IntertwinesUnitAt.comp {Z W : Center C} {f : 𝟙_ C ⟶ Z.1} {T : C}
    (h : IntertwinesUnitAt Z f T) (g : Z ⟶ W) : IntertwinesUnitAt W (f ≫ g.f) T := by
  unfold IntertwinesUnitAt at *
  rw [comp_whiskerRight, Category.assoc, g.comm, ← Category.assoc, h, whiskerLeft_comp]
  simp only [Category.assoc]

theorem intertwinesUnitAt_comp_iff {Z W : Center C} (f : 𝟙_ C ⟶ Z.1) (T : C) (g : Z ⟶ W) :
    IntertwinesUnitAt W (f ≫ g.f) T ↔
      (f ▷ T ≫ (Z.2.β T).hom) ≫ T ◁ g.f = ((λ_ T).hom ≫ (ρ_ T).inv ≫ T ◁ f) ≫ T ◁ g.f := by
  unfold IntertwinesUnitAt
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, g.comm]

section
variable [BraidedCategory C] (a b : C)
set_option quotPrecheck false in
local notation "W" => (Center.ofBraided C).obj a ⊗ reverseBraided.obj b

/-- A map into a pair of central lifts respects the crossing whenever the negative
factor centralizes the test object. -/
theorem intertwines_pair_of_centralizes (f : 𝟙_ C ⟶ a ⊗ b) {T : C} (h : Centralizes b T) :
    IntertwinesUnitAt W f T := by
  have eq : (W.2.β T).hom = (β_ (a ⊗ b) T).hom := by
    rw [braiding_tensor_left_hom]
    change (α_ a b T).hom ≫ a ◁ (β_ T b).inv ≫ _ = _
    rw [← (centralizes_iff_braiding ..).mp h]
    rfl
  unfold IntertwinesUnitAt
  rw [eq]
  exact (braiding_naturality_left f T).trans (by rw [braiding_tensorUnit_left, Category.assoc])
end

end CatLib.FusionCenter
namespace CatLib.ClosedSimpleClasses
open FusionCenter
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
  (S : ClosedSimpleClasses k C)

/-- A nonzero relative unit map into a pair of simple central lifts forces the
negative factor to belong to the centralizer. -/
theorem negative_mem_of_relative_pair_map (a b : C) [Simple a] [Simple b]
    (f : 𝟙_ C ⟶ a ⊗ b) (nz : f ≠ 0)
    (h : ∀ U, S.property U → IntertwinesUnitAt ((Center.ofBraided C).obj a ⊗ reverseBraided.obj b) f U) :
    S.centralizer.property b := by
  let F := S.property.ι
  let P := RelativeCenter.positive F
  let N := RelativeCenter.negative F
  let A := P.obj a
  let B := N.obj b
  let A' := P.obj (aᘁ : C)
  let t : 𝟙_ (RelativeCenter F) ⟶ A ⊗ B := ⟨f, fun U => by
    change f ▷ U.obj ≫ _ = ((λ_ U.obj).hom ≫ (ρ_ U.obj).inv) ≫ U.obj ◁ f
    rw [Category.assoc]
    exact h U.obj U.property⟩
  let := RelativeCenter.positivePairing F a (aᘁ : C)
  let e := tensorLeftHomLinearEquiv k (𝟙_ (RelativeCenter F)) A A' B
  let g : A' ⟶ B := (ρ_ A').inv ≫ e.symm t
  have ne : g.f ≠ 0 := by
    intro z
    have zero : g = 0 := RelativeCenter.Hom.ext z
    have ze : e.symm t = 0 := (cancel_epi (ρ_ A').inv).mp (by simpa only [comp_zero] using zero)
    exact nz (congrArg RelativeCenter.Hom.f (e.symm.map_eq_zero_iff.mp ze))
  let := simple_rightDual k a
  let : IsIso g.f := isIso_of_hom_simple (X := (aᘁ : C)) (Y := b) ne
  have ha : S.centralizer.property (aᘁ : C) := by
    rw [centralizer, centralizerClasses_property]
    exact fun U hU => RelativeCenter.centralizes_of_sectionMono F g ⟨U,hU⟩
  exact S.centralizer.property.prop_of_epi g.f ha

universe u

private theorem doubleCentralizer_standard {K : Type u} [Field K] [IsAlgClosed K]
    {B : Type (u+1)} [CategoryTheory.Category.{u} B] [BraidedFusionCategory K B]
    [Fintype (SimpleClass B)] (T : ClosedSimpleClasses K B) :
    T.centralizer.centralizer = T ⊔ (⊤ : ClosedSimpleClasses K B).centralizer := by
  let Z := (⊤ : ClosedSimpleClasses K B).centralizer
  apply le_antisymm _ T.sup_mugerCenter_le_doubleCentralizer
  rw [← property_le_iff,centralizer,centralizerClasses_property,centralizer,
    centralizerClasses_property,T.isTensor.double_centralizer K]
  apply IsTensorSubcategory.join_le K (T ⊔ Z).isTensor
  · exact (property_le_iff T _).mpr le_sup_left
  · have t : Z.property = braidedCentralizer (⊤ : ObjectProperty B) := by
      unfold Z
      rw [centralizer,centralizerClasses_property,property_top]
    rw [← t]
    exact (property_le_iff Z _).mpr le_sup_right

/-- Müger's double centralizer theorem in an arbitrary braided fusion category.
The additional generators are exactly the transparent objects of the ambient category. -/
theorem doubleCentralizer :
    S.centralizer.centralizer = S ⊔ (⊤ : ClosedSimpleClasses k C).centralizer := by
  obtain ⟨B,c,b,⟨E⟩⟩ := BraidedFusionCategory.exists_standard_model k C
  let := SimpleClass.fintype k B
  apply (comapEquivalence k E.equiv).injective
  rw [← centralizer_comapEquivalence, ← centralizer_comapEquivalence, map_sup,
    ← centralizer_comapEquivalence, map_top, doubleCentralizer_standard]

/-- In a nondegenerate braided ambient category, the double centralizer of every
fusion subcategory is the subcategory itself, in arbitrary characteristic. -/
theorem doubleCentralizer_of_ambient_nondegenerate (nd : IsMugerNondegenerate C) :
    S.centralizer.centralizer = S := by
  rw [S.doubleCentralizer]
  apply sup_eq_left.mpr
  rw [← property_le_iff,centralizer,centralizerClasses_property,property_top,nd]
  let := SimpleClass.fintype k C
  rintro X ⟨m,⟨e⟩⟩
  exact S.isTensor.of_iso e.symm (S.isTensor.sum _ (fun _ => S.isTensor.unit))

end CatLib.ClosedSimpleClasses
