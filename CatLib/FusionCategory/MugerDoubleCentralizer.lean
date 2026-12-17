/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 19:53:38 +08:00
-/
module

public import CatLib.FusionCategory.Center.SubcategoryTest
public import CatLib.FusionCategory.Center.RelativePairs
public import CatLib.FusionCategory.Center.NondegeneratePairs
public import CatLib.FusionCategory.Center.MugerNondegenerate
public import CatLib.FusionCategory.Center.Subcategory
public import CatLib.FusionCategory.SubcategoryJoin

/-! # Double centralization inside a nondegenerate braided fusion category

The support projector detects a fusion subcategory by a map into central
induction. Factoring the simple constituents of induction into the two
braided sections shows that its double centralizer passes the same test.
See EGNO, *Tensor Categories*, §8.21.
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
  [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)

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

variable [CharZero k]

/-- In a nondegenerate braided ambient category, the double centralizer of every
fusion subcategory is the subcategory itself. -/
theorem doubleCentralizer_of_ambient_nondegenerate (nd : IsMugerNondegenerate C) :
    S.centralizer.centralizer = S := by
  classical
  let := fusionCategory_center k C
  let := FusionCategory.ofExisting k (Center C)
  let := FiniteAbelianCategory.finite_simples (C := Center C) (k := k)
  let := Fintype.ofFinite (SimpleClass (Center C))
  apply le_antisymm _ S.le_centralizer_centralizer
  rw [← property_le_iff]
  intro T hT
  let Z := centralInductionObj k (𝟙_ C)
  let f := unitEndMap k (simpleSupportProjector k S.mem)
  apply (support_intertwines_iff k S T).mp
  have original (U : C) (hU : S.property U) : IntertwinesUnitAt Z f U :=
    (support_intertwines_iff k S U).mpr hU
  have onPairs (a b : SimpleClass C) (g : Z ⟶ (Center.ofBraided C).obj a.rep ⊗ reverseBraided.obj b.rep) :
      IntertwinesUnitAt _ (f ≫ g.f) T := by
    by_cases zero : f ≫ g.f = 0
    · rw [zero]
      simp [IntertwinesUnitAt]
    have hb := S.negative_mem_of_relative_pair_map a.rep b.rep (f ≫ g.f) zero (fun U h => (original U h).comp g)
    rw [centralizer, centralizerClasses_property] at hT
    exact intertwines_pair_of_centralizes _ _ _ (hT b.rep hb).symm
  have onSimple (i : SimpleClass (Center C)) (g : Z ⟶ i.rep) : IntertwinesUnitAt i.rep (f ≫ g.f) T := by
    obtain ⟨⟨a,b⟩, rfl⟩ := (Nondegenerate.braidedPairEquiv k nd).surjective i
    simp only [Nondegenerate.braidedPairEquiv_apply] at g ⊢
    let e := Nondegenerate.braidedPairLabelRepIso (K := k) nd a b
    have h := (onPairs a b (g ≫ e.hom)).comp e.inv
    simpa only [Center.comp_f, Category.assoc, ← Center.comp_f, Iso.hom_inv_id, Center.id_f, Category.comp_id] using h
  obtain ⟨n,v,⟨e⟩⟩ := exists_rep_decomposition k Z
  let F := Center.forget C ⋙ tensorLeft T
  let w := F.mapIso e ≪≫ F.mapBiproduct (fun j => (v j).rep)
  apply (cancel_mono w.hom).mp
  apply biproduct.hom_ext
  intro j
  let g := e.hom ≫ biproduct.π (fun j => (v j).rep) j
  have proj : w.hom ≫ biproduct.π _ j = F.map g := by
    change (F.map e.hom ≫ F.biproductComparison _) ≫ _ = _
    rw [Category.assoc, F.biproductComparison_π, Functor.map_comp]
  have fmap : F.map g = T ◁ g.f := rfl
  simp only [Category.assoc, proj, fmap]
  simpa only [Category.assoc, f] using (intertwinesUnitAt_comp_iff f T g).mp (onSimple _ g)

/-- Müger's double centralizer theorem in an arbitrary braided fusion category.
The additional generators are exactly the transparent objects of the ambient category. -/
theorem doubleCentralizer :
    S.centralizer.centralizer = S ⊔ (⊤ : ClosedSimpleClasses k C).centralizer := by
  classical
  let := FusionCategory.center k C
  let := BraidedFusionCategory.ofExisting k (Center C)
  let := FiniteAbelianCategory.finite_simples (C := Center C) (k := k)
  let := Fintype.ofFinite (SimpleClass (Center C))
  let H := positiveClasses k C
  let N := negativeClasses k C
  let A := H ⊓ underlyingClasses S
  let J := A ⊔ N
  let K := S ⊔ (⊤ : ClosedSimpleClasses k C).centralizer
  let P := Center.ofBraided C
  have pos (X : C) : H.property (P.obj X) := (positiveClasses_property _).mpr (fun _ => rfl)
  have neg (X : C) : N.property (reverseBraided.obj X) := (negativeClasses_property _).mpr (fun _ => rfl)
  have inJ {X : C} (hx : S.property X) : J.property (P.obj X) := by
    apply (property_le_iff A J).mpr le_sup_left
    rw [show A = _ from rfl, property_inf]
    exact ⟨pos X,(underlyingClasses_property S _).mpr hx⟩
  have negJ (X : C) : J.property (reverseBraided.obj X) :=
    (property_le_iff N J).mpr le_sup_right _ (neg X)
  have meet : H ⊓ J ≤ underlyingClasses K := by
    rw [show J = _ from rfl, inf_sup_of_le A N H (show A ≤ H from inf_le_left)]
    apply sup_le
    · intro i hi
      exact (property_le_iff S K).mpr le_sup_left _ hi.2
    · intro i hi
      have hp := (positiveClasses_property i.rep).mp ((H.simple_rep i).mpr hi.1)
      have hn := (negativeClasses_property i.rep).mp ((N.simple_rep i).mpr hi.2)
      apply (property_le_iff (⊤ : ClosedSimpleClasses k C).centralizer K).mpr le_sup_right
      rw [centralizer, centralizerClasses_property]
      exact fun X _ => (centralizes_iff_braiding ..).mpr ((hp X).symm.trans (hn X))
  apply le_antisymm _ S.sup_mugerCenter_le_doubleCentralizer
  rw [← property_le_iff]
  intro T ht
  apply (underlyingClasses_property K (P.obj T)).mp
  apply (property_le_iff (H ⊓ J) _).mpr meet
  rw [property_inf]
  refine ⟨pos T, ?_⟩
  rw [← J.doubleCentralizer_of_ambient_nondegenerate (isMugerNondegenerate_center k), centralizer,
    centralizerClasses_property]
  intro Z hz
  rw [centralizer, centralizerClasses_property] at hz
  have hp (X : C) := (centralizes_negative_iff Z X).mp (hz _ (negJ X))
  have base : S.centralizer.property Z.1 := by
    rw [centralizer, centralizerClasses_property]
    exact fun X hx => (centralizes_iff_braiding ..).mpr ((hp X).symm.trans
      ((centralizes_positive_iff Z X).mp (hz _ (inJ hx))))
  rw [centralizer, centralizerClasses_property] at ht
  apply Centralizes.symm
  apply (centralizes_positive_iff Z T).mpr
  exact (hp T).trans ((centralizes_iff_braiding ..).mp (ht _ base).symm)

end CatLib.ClosedSimpleClasses
