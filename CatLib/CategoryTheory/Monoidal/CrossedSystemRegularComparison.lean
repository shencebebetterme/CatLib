/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:23:22 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CrossedSystemRegularAction
public import CatLib.CategoryTheory.Monoidal.CrossedSystemPush
public import CatLib.CategoryTheory.Monoidal.CrossedSystemInduction
public import CatLib.CategoryTheory.Monoidal.TensorCompatibility

/-! # Recovering a tensor functor on pairs from the regular action -/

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

abbrev regularBase := S.neutralAction ⋙ RightTranslation.eval S.Part

instance regularBaseAdditive : S.regularBase.Additive where
  map_add {X Y} f r := by
    change (S.tag 1).map ((f+r) ▷ S.unitObj) =
      (S.tag 1).map (f ▷ S.unitObj) + (S.tag 1).map (r ▷ S.unitObj)
    simp

instance regularBaseLinear : S.regularBase.Linear k where
  map_smul {X Y} f a := by
    change (S.tag 1).map ((a • f) ▷ S.unitObj) =
      a • (S.tag 1).map (f ▷ S.unitObj)
    simp

variable {E : Type*} [Category* E] [MonoidalCategory E] [Preadditive E] [Linear k E]
    [MonoidalPreadditive E] [MonoidalLinear k E]
    (F : S.Part ⥤ E) [F.Additive] [F.Linear k] [F.Monoidal]
open Functor.OplaxMonoidal

abbrev afterEval := RightTranslation.eval S.Part ⋙ F

abbrev generatorBase := S.neutralAction ⋙ S.afterEval F

instance generatorBaseAdditive : (S.generatorBase F).Additive :=
  inferInstanceAs (S.regularBase ⋙ F).Additive

instance generatorBaseLinear : (S.generatorBase F).Linear k :=
  (inferInstance : (S.regularBase ⋙ F).Linear k)

def generatorImage : S.data.Image (S.generatorBase F) :=
  S.regularImage.push (S.afterEval F)

theorem regular_right (g : G) {A B : D} (f : A ⟶ B) :
    (tensorRight (𝟙_ S.Part)).map ((S.tag g).map f) =
      (RightTranslation.eval S.Part).map (S.neutralAction.map f ▷ S.lineOp g) := by
  change S.products.map ((S.tag g).map f) ((S.tag 1).map (𝟙 S.unitObj)) =
    (S.tag (g*1)).map (f ▷ (S.data.R g 1).obj S.unitObj)
  rw [S.products_map]
  simp only [mulMap,CategoryTheory.Functor.map_id,tensorHom_id]

def generatorIso : F ≅ (S.generatorImage F).assembly :=
  NatIso.ofComponents (fun X =>
    let x : S.Pairs := X
    F.mapIso (ρ_ X).symm ≪≫
      (Functor.Monoidal.μIso (S.afterEval F) (S.neutralOp x.obj) (S.lineOp x.degree)).symm) (by
      rintro ⟨g,A⟩ ⟨h,B⟩ f
      by_cases e : g = h
      · subst h
        obtain ⟨r,rfl⟩ := (S.tag g).map_surjective (X := A) (Y := B) f
        have t : (S.generatorImage F).assembly.map ((S.tag g).map r) =
            (S.afterEval F).map (S.neutralAction.map r) ▷ (S.afterEval F).obj (S.lineOp g) :=
          OrthogonalSum.fold_map (S.generatorImage F).slice r
        rw [t]
        simp only [Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,assoc]
        erw [← F.map_comp_assoc,rightUnitor_inv_naturality,F.map_comp,assoc,show _ ▷ (𝟙_ S.Part) = _ from S.regular_right g r]
        exact congrArg (_ ≫ ·) (δ_natural_left (S.afterEval F) (S.neutralAction.map r) (S.lineOp g)).symm
      · rw [show f = 0 from orthogonal f e]
        simp)

omit [Preadditive E] [Linear k E] [MonoidalPreadditive E] [MonoidalLinear k E] [F.Additive] [F.Linear k] in
theorem after_tensor (X Y : S.Part) :
    Functor.OplaxMonoidal.δ F X Y ≫ (F.map (ρ_ X).inv ⊗ₘ F.map (ρ_ Y).inv) =
      F.map (ρ_ (X ⊗ Y)).inv ≫ (S.afterEval F).map (S.regularComparison X Y).hom ≫
        Functor.OplaxMonoidal.δ (S.afterEval F) (S.regularOp X) (S.regularOp Y) := by
  rw [Functor.OplaxMonoidal.δ_natural,← S.regular_tensor,Functor.map_comp,Functor.map_comp,assoc,assoc]
  rfl

omit [Linear k E] [MonoidalLinear k E] [F.Linear k] in
theorem generator_tensor (X Y : S.Part) :
    Functor.OplaxMonoidal.δ F X Y ≫
        ((S.generatorIso F).hom.app X ⊗ₘ (S.generatorIso F).hom.app Y) =
      (S.generatorIso F).hom.app (X ⊗ Y) ≫
        Functor.OplaxMonoidal.δ (S.generatorImage F).assembly X Y := by
  obtain ⟨g,V⟩ := X
  obtain ⟨h,W⟩ := Y
  have w := S.regularImage.push_eval (S.afterEval F) (rfl : g*h = g*h) V W
  simp only [generatorIso,NatIso.ofComponents_hom_app,Iso.trans_hom,Iso.symm_hom,
    Functor.mapIso_hom,← tensorHom_comp_tensorHom]
  rw [← assoc,S.after_tensor,assoc,assoc,assoc]
  exact congrArg (_ ≫ ·) w

instance : (S.generatorIso F).hom.IsMonoidal := by
  apply isMonoidal_of_tensor
  intro X Y
  apply (cancel_epi (Functor.OplaxMonoidal.δ F X Y)).mp
  rw [Functor.Monoidal.δ_μ_assoc,← assoc,S.generator_tensor,assoc,Functor.Monoidal.δ_μ,comp_id]

end CatLib.CrossedSystem.LinearData
