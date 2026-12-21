/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:20:58 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CrossedSystemActionLaws

/-! # The regular generator comparison recovers the associator -/

@[expose] public section
noncomputable section
namespace CatLib.CrossedSystem.LinearData
open CategoryTheory MonoidalCategory OrthogonalSum Category
open scoped Classical Prod
set_option maxHeartbeats 1200000
variable {k G D : Type*} [Field k] [Group G] [Category* D] [MonoidalCategory D]
    [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
variable (S : LinearData k G D)
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
open FactorTrees FactorImage Functor.OplaxMonoidal


omit [MonoidalLinear k D] in
theorem prepend_tagIso (V : D) {g h : G} (p : g = h) {A B : D} (e : A ≅ B) :
    (S.prepend V).map (S.tagIso p e).hom = (S.tagIso p (whiskerLeftIso V e)).hom := by
  subst h
  exact S.prepend_map V g e.hom

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
theorem erase_iso {g h : G} (p : g = h) {A B : D} (e : A ≅ B) :
    S.erase.map (S.tagIso p e).hom = e.hom := congrArg Iso.hom (S.erase_tagIso p e)

theorem regular_move (g h : G) (Y : D) (Z : S.Pairs) :
    (S.regularImage.lineEval (rfl : g*h = g*h) Y).inv.app.app Z =
      (S.actIso g ((S.tag h).obj Y) Z).hom := by
  unfold Image.lineEval liftPair
  rw [Image.prod_self,pair_at]
  simp only [FactorTrees.insert,Iso.trans_inv,Iso.symm_inv,Iso.refl_inv,whiskerLeftIso_inv,
    whiskerRightIso_inv,whiskerLeft_id,comp_at,assoc_at,inv_at,right_at]
  erw [id_comp,id_comp,comp_id]
  let l := Z.degree
  let B := Z.obj
  let A := (S.data.twist g).obj Y
  let U := S.data.factor g h
  change (S.tag (g*(h*l))).map ((S.data.translation g (h*l)).δ Y ((S.data.R h l).obj B)).hom ≫
    (S.prepend A).map (S.tagIso (mul_assoc g h l).symm (S.data.compose l (g := g) (h := h) rfl rfl B)).hom ≫
    (S.tag (g*h*l)).map (α_ A U ((S.data.R (g*h) l).obj B)).inv =
    (S.tagIso (mul_assoc g h l).symm (S.data.move l (g := g) (h := h) rfl rfl Y B)).hom
  rw [prepend_tagIso]
  apply S.erase.map_injective
  rw [Functor.map_comp,Functor.map_comp,S.erase_tag,S.erase_tag,erase_iso,erase_iso]
  rfl

def regularOp (X : S.Pairs) := S.neutralOp X.obj ⊗ S.lineOp X.degree

def regularComparison (X Y : S.Pairs) :
    S.regularOp (S.products.obj X Y) ≅ S.regularOp X ⊗ S.regularOp Y :=
  S.regularImage.evalIso (g := X.degree) (h := Y.degree) rfl X.obj Y.obj

theorem regular_structure (X Y Z : S.Pairs) :
    (S.regularComparison X Y).inv.app.app Z = ((S.regularOp X).σ Y Z).hom := by
  unfold regularComparison Image.evalIso
  rw [pair_at,regular_move]
  simp only [FactorTrees.append,Iso.trans_inv,Iso.symm_inv,Iso.refl_inv,
    whiskerRightIso_inv,id_whiskerRight,comp_at,assoc_at]
  erw [id_comp,id_comp]
  rfl

theorem regular_assoc (X Y Z : S.Part) :
    ((S.regularOp X).σ Y Z).hom = (α_ X Y Z).inv := by
  rw [S.inv_app]
  obtain ⟨g,A⟩ := X
  obtain ⟨h,B⟩ := Y
  obtain ⟨l,C⟩ := Z
  change (S.prepend A).map (S.tagIso (mul_assoc g h l).symm
      (S.data.move l (g := g) (h := h) rfl rfl B C)).hom ≫
      (S.tag (g*h*l)).map (α_ _ _ _).inv = _
  rw [prepend_tagIso]
  apply S.erase.map_injective
  rw [Functor.map_comp,S.erase_tag]
  rw [erase_iso]
  exact (congrArg Iso.hom (S.erase_app g h l A B C)).symm


theorem regular_map (X : S.Part) {Y Z : S.Part} (f : Y ⟶ Z) :
    (S.regularOp X).run.map f = X ◁ f := by
  obtain ⟨g,A⟩ := X
  obtain ⟨h,B⟩ := Y
  obtain ⟨l,C⟩ := Z
  by_cases p : h = l
  · subst l
    obtain ⟨r,rfl⟩ := (S.tag h).map_surjective (X := B) (Y := C) f
    change (S.prepend A).map ((S.shift g).map ((S.tag h).map r)) =
      S.products.map ((S.tag g).map (𝟙 A)) ((S.tag h).map r)
    rw [shift_map,prepend_map,S.products_map]
    simp only [mulMap,id_tensorHom]
  · rw [show f = 0 from orthogonal f p]
    change (S.prepend A).map ((S.shift g).map (0 : (⟨h,B⟩ : S.Pairs) ⟶ ⟨l,C⟩)) =
      S.products.map ((S.tag g).map (𝟙 A)) 0
    simp

theorem regular_value (X Y : S.Part) :
    ((S.regularOp X).value Y).hom = (ρ_ X).inv ▷ Y := by
  change (S.regularOp X).run.map (λ_ Y).inv ≫ ((S.regularOp X).σ _ Y).hom = _
  rw [regular_map,regular_assoc]
  exact triangle_assoc_comp_left_inv X Y

theorem regular_hom (X Y Z : S.Part) :
    (S.regularComparison X Y).hom.app.app Z = (α_ X Y Z).hom := by
  rw [← cancel_mono (α_ X Y Z).inv,Iso.hom_inv_id,← S.regular_assoc,← S.regular_structure]
  exact congrArg (fun f : S.regularOp (S.products.obj X Y) ⟶ S.regularOp (S.products.obj X Y) =>
    f.app.app Z) (S.regularComparison X Y).hom_inv_id

theorem regular_tensor (X Y : S.Part) :
    (ρ_ (X ⊗ Y)).inv ≫ (RightTranslation.eval S.Part).map (S.regularComparison X Y).hom ≫
        Functor.OplaxMonoidal.δ (RightTranslation.eval S.Part) (S.regularOp X) (S.regularOp Y) =
      (ρ_ X).inv ⊗ₘ (ρ_ Y).inv := by
  change _ ≫ (S.regularComparison X Y).hom.app.app (𝟙_ S.Part) ≫
    ((S.regularOp X).value (Y ⊗ 𝟙_ S.Part)).hom = _
  rw [regular_hom,regular_value,rightUnitor_tensor_inv,assoc,Iso.inv_hom_id_assoc]
  exact (tensorHom_def' _ _).symm

end CatLib.CrossedSystem.LinearData
