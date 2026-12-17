/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:02:06 +08:00
-/
module

public import CatLib.TensorCategory.Center.RelativeCrossing

/-! # The relative half-braiding on the induction end

By the defining property of the crossing, each side of a coherence
diagram can be tested on the universal evaluation at a further object.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeEnd

open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {D : Type*} [Category* D] [MonoidalCategory D] {P : ObjectProperty D} [P.IsMonoidal]

variable [RigidCategory D] {V : D} (p : Presentation P V)
local notation "C" => P.FullSubcategory

variable (d : ∀ T : P.FullSubcategory, P (ᘁT.obj))

theorem crossing_natural {T S : P.FullSubcategory} (a : T ⟶ S) :
    p.obj ◁ a.hom ≫ (crossing p d S).hom = (crossing p d T).hom ≫ a.hom ▷ p.obj := by
  apply ext_tensor p
  intro U
  have hn : p.obj ◁ (a.hom ▷ U.obj) ≫ p.ev.app (S ⊗ U) =
      p.ev.app (T ⊗ U) ≫ (a.hom ▷ U.obj) ▷ V := p.ev.naturality (a ▷ U)
  simp only [comp_whiskerRight, Category.assoc]
  rw [crossing_eval, associator_naturality_middle_assoc, reassoc_of% hn, associator_naturality_left]
  calc
    _ = ((α_ p.obj T.obj U.obj).hom ≫ p.ev.app (T ⊗ U) ≫ (α_ T.obj U.obj V).hom) ≫
        a.hom ▷ (U.obj ⊗ V) := by simp
    _ = _ := by
      rw [← crossing_eval p d T U]
      simp only [Category.assoc, associator_naturality_left_assoc]
      exact (crossing p d T).hom ▷ U.obj ≫= ((α_ T.obj p.obj U.obj).hom ≫=
        whisker_exchange a.hom (p.ev.app U))

omit [RigidCategory D] in
private theorem evaluation_assoc (T S U : P.FullSubcategory) :
    p.ev.app ((T ⊗ S) ⊗ U) =
      p.obj ◁ (α_ T.obj S.obj U.obj).hom ≫ p.ev.app (T ⊗ (S ⊗ U)) ≫
        (α_ T.obj S.obj U.obj).inv ▷ V := by
  have e : p.obj ◁ (α_ T.obj S.obj U.obj).hom ≫ p.ev.app (T ⊗ (S ⊗ U)) =
      p.ev.app ((T ⊗ S) ⊗ U) ≫ (α_ T.obj S.obj U.obj).hom ▷ V :=
    p.ev.naturality (α_ T S U).hom
  rw [← Category.assoc, e, Category.assoc, ← comp_whiskerRight]
  simp

theorem crossing_monoidal (T S : P.FullSubcategory) :
    (crossing p d (T ⊗ S)).hom = (α_ p.obj T.obj S.obj).inv ≫
      (crossing p d T).hom ▷ S.obj ≫ (α_ T.obj p.obj S.obj).hom ≫
      T.obj ◁ (crossing p d S).hom ≫ (α_ T.obj S.obj p.obj).inv := by
  apply ext_tensor p
  intro U
  rw [crossing_eval, evaluation_assoc]
  have h₁ := crossing_eval p d T (S ⊗ U)
  have h₂ := crossing_eval p d S U
  change (crossing p d T).hom ▷ (S.obj ⊗ U.obj) ≫ (α_ T.obj p.obj (S.obj ⊗ U.obj)).hom ≫
    T.obj ◁ p.ev.app (S ⊗ U) = (α_ p.obj T.obj (S.obj ⊗ U.obj)).hom ≫
    p.ev.app (T ⊗ (S ⊗ U)) ≫ (α_ T.obj (S.obj ⊗ U.obj) V).hom at h₁
  calc
    _ = ((α_ p.obj T.obj S.obj).inv ▷ U.obj) ≫ (α_ (p.obj ⊗ T.obj) S.obj U.obj).hom ≫
        ((α_ p.obj T.obj (S.obj ⊗ U.obj)).hom ≫ p.ev.app (T ⊗ (S ⊗ U)) ≫
          (α_ T.obj (S.obj ⊗ U.obj) V).hom) ≫
        T.obj ◁ (α_ S.obj U.obj V).hom ≫ (α_ T.obj S.obj (U.obj ⊗ V)).inv := by monoidal
    _ = ((α_ p.obj T.obj S.obj).inv ▷ U.obj) ≫ (α_ (p.obj ⊗ T.obj) S.obj U.obj).hom ≫
        (crossing p d T).hom ▷ (S.obj ⊗ U.obj) ≫ (α_ T.obj p.obj (S.obj ⊗ U.obj)).hom ≫
        T.obj ◁ (α_ p.obj S.obj U.obj).inv ≫
        T.obj ◁ ((α_ p.obj S.obj U.obj).hom ≫ p.ev.app (S ⊗ U) ≫ (α_ S.obj U.obj V).hom) ≫
        (α_ T.obj S.obj (U.obj ⊗ V)).inv := by rw [← h₁]; monoidal
    _ = _ := by rw [← h₂]; monoidal

/-- The induction end is central with respect to the test category. -/
def inductionObj : RelativeCenter P.ι := ⟨p.obj, {
  β := crossing p d
  naturality f := crossing_natural p d f
  monoidal T S := by
    change p.obj ◁ 𝟙 _ ≫ _ = _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ 𝟙 _ ▷ p.obj
    simp only [whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
    exact crossing_monoidal p d T S }⟩

end CatLib.RelativeEnd
