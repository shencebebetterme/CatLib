/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:01:06 +08:00
-/
module

public import CatLib.TensorCategory.Center.RelativeMates

/-! # Crossing the relative end with a test object

Both tensor orders represent the same families. Their comparison is
characterized by a single equation with the universal evaluation.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeEnd

open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {D : Type*} [Category* D] [MonoidalCategory D] {P : ObjectProperty D} [P.IsMonoidal]

variable [RigidCategory D] {V : D} (p : Presentation P V)
local notation "C" => P.FullSubcategory


theorem leftEquiv_precomp {A B T : D} (f : A ⟶ B) (g : B ⟶ T ⊗ p.obj) :
    leftEquiv p A T (f ≫ g) = (left P).map f ≫ leftEquiv p B T g := by
  ext X
  simp only [NatTrans.comp_app, leftEquiv_app, comp_whiskerRight, Category.assoc]
  rfl

theorem rightEquiv_precomp {A B : D} {T : P.FullSubcategory} {h : P (ᘁT.obj)}
    (f : A ⟶ B) (g : B ⟶ p.obj ⊗ T.obj) :
    rightEquiv p A T h (f ≫ g) = (left P).map f ≫ rightEquiv p B T h g := by
  ext X
  simp only [NatTrans.comp_app, rightEquiv_app, comp_whiskerRight, Category.assoc]
  rfl

/-- Evaluations distinguish maps into a tensor product with the end. -/
theorem ext_tensor {A T : D} (f g : A ⟶ T ⊗ p.obj)
    (e : ∀ X : P.FullSubcategory, f ▷ X.obj ≫ (α_ T p.obj X.obj).hom ≫ T ◁ p.ev.app X =
      g ▷ X.obj ≫ (α_ T p.obj X.obj).hom ≫ T ◁ p.ev.app X) : f = g := by
  apply (leftEquiv p A T).injective
  ext X
  rw [leftEquiv_app, leftEquiv_app, e]

variable (d : ∀ T : P.FullSubcategory, P (ᘁT.obj))

/-- The crossing uses only closure of the subcategory under left duals. -/
def crossing (T : P.FullSubcategory) : p.obj ⊗ T.obj ≅ T.obj ⊗ p.obj := by
  let l (A : D) := leftEquiv p A T.obj
  let r (A : D) := rightEquiv p A T (d T)
  let u := (l _).symm (r _ (𝟙 _))
  let v := (r _).symm (l _ (𝟙 _))
  refine ⟨u, v, ?_, ?_⟩
  · apply (r _).injective
    calc
      _ = (left P).map u ≫ r _ v := rightEquiv_precomp p u v
      _ = (left P).map u ≫ l _ (𝟙 _) := by rw [show r _ v = _ from (r _).apply_symm_apply _]
      _ = l _ u := by simpa using (leftEquiv_precomp p u (𝟙 _)).symm
      _ = _ := (l _).apply_symm_apply _
  · apply (l _).injective
    calc
      _ = (left P).map v ≫ l _ u := leftEquiv_precomp p v u
      _ = (left P).map v ≫ r _ (𝟙 _) := by rw [show l _ u = _ from (l _).apply_symm_apply _]
      _ = r _ v := by simpa using (rightEquiv_precomp p (h := d T) v (𝟙 _)).symm
      _ = _ := (r _).apply_symm_apply _

theorem crossing_eval (T U : P.FullSubcategory) :
    (crossing p d T).hom ▷ U.obj ≫ (α_ T.obj p.obj U.obj).hom ≫ T.obj ◁ p.ev.app U =
      (α_ p.obj T.obj U.obj).hom ≫ p.ev.app (T ⊗ U) ≫ (α_ T.obj U.obj V).hom := by
  have e : leftEquiv p _ T.obj (crossing p d T).hom = rightEquiv p _ T (d T) (𝟙 _) :=
    (leftEquiv p _ T.obj).apply_symm_apply _
  simpa only [leftEquiv_app, rightEquiv_app, id_whiskerRight, Category.id_comp] using
    congrArg (fun a => NatTrans.app a U) e

end CatLib.RelativeEnd
