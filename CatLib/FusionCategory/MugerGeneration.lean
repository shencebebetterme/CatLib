/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 19:16:01 +08:00
-/
module

public import CatLib.FusionCategory.Center.NondegenerateFusion
public import CatLib.FusionCategory.Center.RelativePairs
public import CatLib.FusionCategory.Center.NondegeneratePairs

/-! # Generation by a nondegenerate subcategory and its centralizer

For a nonzero object `X`, the relative object obtained from its positive
lift and the negative lift of its dual contains the unit in its underlying
object. Its supported part is therefore a nonzero object in the center of
the subcategory. Factorization of that center gives a centralizing simple
constituent by tensor adjunction. Compare EGNO, Theorem 8.21.4.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory
namespace CatLib.ClosedSimpleClasses
open FusionCenter
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)

/-- The two lifts of subcategory objects give the same relative pair whether the
ordinary central lifts are formed before inclusion or the relative lifts after it. -/
def pairInclusionIso (a b : S.Category) :
    (RelativeCenter.ofSubcategory S.property).obj ((Center.ofBraided S.Category).obj a ⊗ reverseBraided.obj b) ≅
    (RelativeCenter.positive S.property.ι).obj a.obj ⊗ (RelativeCenter.negative S.property.ι).obj b.obj :=
  RelativeCenter.isoMk (Iso.refl _) (fun U => by
    change 𝟙 _ ▷ _ ≫ _ = _ ≫ _ ◁ 𝟙 _
    rw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
    rfl)

section
attribute [local instance] fusionCategory
variable [IsFusionCategory k (Center S.Category)]

private theorem exists_center_simple_map {Y : RelativeCenter S.property.ι}
    (f : 𝟙_ C ⟶ Y.1) (hf : f ≠ 0) :
    ∃ (b : SimpleClass (Center S.Category))
      (g : (RelativeCenter.ofSubcategory S.property).obj b.rep ⟶ Y), g.f ≠ 0 := by
  let := S.fusionCategory
  let p := S.supportedPart Y.1
  let Z := supportedCenterObj Y p
  let m := supportedCenterι Y p
  have nz : p.ι ≠ 0 := fun h => hf (by rw [← p.lift_ι S.property.prop_unit f, h, comp_zero])
  by_contra! empty
  apply nz
  have zero : (𝟙 Z : Z ⟶ Z) = 0 := by
    apply FusionCenter.hom_ext_from_simple k
    intro b g
    rw [Category.comp_id, comp_zero]
    have eq := empty b ((RelativeCenter.ofSubcategory S.property).map g ≫ m)
    change g.f.hom ≫ p.ι = 0 at eq
    apply Center.ext
    apply S.property.ι.map_injective
    exact (cancel_mono p.ι).mp (eq.trans zero_comp.symm)
  have z := congrArg (fun v : Z ⟶ Z => v.f.hom) zero
  change 𝟙 p.obj = 0 at z
  rw [← Category.id_comp p.ι, z, zero_comp]

/-- Every nonzero object maps nontrivially to a product of a subcategory simple
and an object in its centralizer. -/
theorem exists_map_to_centralizer_product_of_center (nd : IsMugerNondegenerate S.Category)
    (X : C) (hx : 𝟙 X ≠ 0) :
    ∃ (a : SimpleClass S.Category) (i : SimpleClass C), S.centralizer.mem i ∧
      ∃ f : X ⟶ (ᘁi.rep : C) ⊗ a.rep.obj, f ≠ 0 := by
  classical
  let := S.fusionCategory
  let := Fintype.ofEquiv _ S.simpleEquiv.symm
  let := FiniteAbelianCategory.finite_simples (k := k) (C := Center S.Category)
  let := Fintype.ofFinite (SimpleClass (Center S.Category))
  let F := S.property.ι
  let P := RelativeCenter.positive F
  let N := RelativeCenter.negative F
  let Y := P.obj X ⊗ N.obj (Xᘁ : C)
  obtain ⟨z,g,hg⟩ := S.exists_center_simple_map (Y := Y) (η_ X (Xᘁ : C))
    (exactPairing_maps_ne_zero X (Xᘁ : C) hx).1
  let labels := Nondegenerate.braidedPairEquiv k nd
  obtain ⟨⟨a,b⟩,hab⟩ := labels.surjective z
  let e := (Nondegenerate.braidedPairLabelRepIso (K := k) nd a b).symm ≪≫
    eqToIso (congrArg SimpleClass.rep hab)
  let e' := (S.pairInclusionIso a.rep b.rep).symm ≪≫ (RelativeCenter.ofSubcategory S.property).mapIso e
  let h := e'.hom ≫ g
  have hn : h ≠ 0 := by
    intro eq
    have gz : g = 0 := (cancel_epi e'.hom).mp (eq.trans comp_zero.symm)
    exact hg (by rw [gz]; rfl)
  let move := RelativeCenter.pairHomEquiv F k a.rep.obj b.rep.obj X (Xᘁ : C)
  have nn : (move h).f ≠ 0 := fun eq => hn (move.map_eq_zero_iff.mp (RelativeCenter.Hom.ext eq))
  obtain ⟨i, hi, u, hu⟩ := S.exists_centralizing_constituent (move h) nn
  have un : u ≠ 0 := fun eq => hu (by rw [eq, zero_comp])
  let v := (Linear.homCongr k (Iso.refl i.rep) (β_ (Xᘁ : C) a.rep.obj)).trans
    ((tensorRightHomLinearEquiv k i.rep X (Xᘁ : C) a.rep.obj).symm.trans
      (tensorLeftHomLinearEquiv k X (ᘁi.rep : C) i.rep a.rep.obj))
  exact ⟨a, i, hi, v u, fun eq => un (v.map_eq_zero_iff.mp eq)⟩

end

/-- Every nonzero object maps nontrivially to a product of a subcategory simple
and an object in its centralizer. -/
theorem exists_map_to_centralizer_product (nd : IsMugerNondegenerate S.Category)
    (X : C) (hx : 𝟙 X ≠ 0) :
    ∃ (a : SimpleClass S.Category) (i : SimpleClass C), S.centralizer.mem i ∧
      ∃ f : X ⟶ (ᘁi.rep : C) ⊗ a.rep.obj, f ≠ 0 := by
  let := S.fusionCategory
  let := BraidedFusionCategory.ofExisting k S.Category
  let := fusionCategory_center_of_nondegenerate k nd
  exact S.exists_map_to_centralizer_product_of_center nd X hx

end CatLib.ClosedSimpleClasses
