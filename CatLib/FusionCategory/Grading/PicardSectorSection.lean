/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:46:19 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardSectorAssociativity

/-! # The boundary action on a product of sectors

The comparison on the negative section agrees with the given action
tensorator, including after a monoidal change of action representative.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal BraidedAut
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u z

namespace FusionCenter.CoherentTransport
variable {k : Type*} [Field k] {C B : Type*} [Category* C] [Category* B]
    [BraidedFusionCategory k C] [MonoidalCategory B]
    {T : B ⥤ Center C ⥤ Center C} [∀ X, (T.obj X).Monoidal]
    {J : C ⥤ Center C} [J.Monoidal] {E : B ⥤ BraidedAut k C} [E.Monoidal]
    {S : CoherentTransport T} {s : SectionIso T J E}
local notation "A" => action E

/-- On the section, a product followed by an arbitrary sector identification
has the tensorator of the action followed by the same identification. -/
theorem Matches.mul_hom (h : S.Matches s) {M N P : B} (f : M ⊗ N ⟶ P) (X : C) :
    ((S.mul M N).hom ≫ T.map f).app (J.obj (((A).obj M).obj (((A).obj N).obj X))) ≫
      (T.obj P).map (J.map (((actionMul E M N).hom ≫ (A).map f).app X)) ≫
        (s.iso P).hom.app X =
      (T.obj N).map ((s.iso M).hom.app (((A).obj N).obj X)) ≫ (s.iso N).hom.app X := by
  rw [NatTrans.comp_app, NatTrans.comp_app, J.map_comp, Category.assoc, Functor.map_comp_assoc,
    ← (T.map f).naturality_assoc, s.natural f]
  exact SectionProduct.extension_spec J (s.iso M) (s.iso N) (s.iso (M ⊗ N)) (actionMul E M N)
    (S.mul M N) (h.mul M N) X

end FusionCenter.CoherentTransport


section
variable {C Z : Type*} [Category* C] [Category* Z] (J : C ⥤ Z)
    {M N P M' N' P' : C ⥤ C} {U V W : Z ⥤ Z}
    (t : M ⋙ J ⋙ U ≅ J) (s : N ⋙ J ⋙ V ≅ J) (r : P ⋙ J ⋙ W ≅ J)
    (v : U ⋙ V ≅ W) (μ : N ⋙ M ⟶ P) (ν : N' ⋙ M' ⟶ P')
    (e : M' ⟶ M) (f : N' ⟶ N) (g : P' ⟶ P)

/-- A change of action through a tensor square preserves the equation for
the trivializations of the section. -/
theorem section_square_of_change
    (h : ∀ X, v.hom.app (J.obj (M.obj (N.obj X))) ≫ W.map (J.map (μ.app X)) ≫ r.hom.app X =
      V.map (t.hom.app (N.obj X)) ≫ s.hom.app X)
    (w : ∀ X, M'.map (f.app X) ≫ e.app (N.obj X) ≫ μ.app X = ν.app X ≫ g.app X) (X : C) :
    v.hom.app (J.obj (M'.obj (N'.obj X))) ≫ W.map (J.map (ν.app X)) ≫
      W.map (J.map (g.app X)) ≫ r.hom.app X =
    V.map (U.map (J.map (e.app (N'.obj X))) ≫ t.hom.app (N'.obj X)) ≫
      V.map (J.map (f.app X)) ≫ s.hom.app X := by
  have ht := t.hom.naturality (f.app X)
  change U.map (J.map (M.map (f.app X))) ≫ t.hom.app _ = _ at ht
  rw [← W.map_comp_assoc, ← J.map_comp, ← w, e.naturality_assoc,
    J.map_comp, W.map_comp_assoc, ← v.hom.naturality_assoc,
    J.map_comp, W.map_comp_assoc, ← v.hom.naturality_assoc, h]
  rw [V.map_comp, Category.assoc, ← V.map_comp_assoc (t.hom.app _), ← ht, V.map_comp_assoc]
  rfl

end

namespace BraidedAut.SectionIso
variable {k : Type*} [Field k] {C A B : Type*} [Category* C] [Category* A] [Category* B]
    [BraidedFusionCategory k C]
    {T : B ⥤ Center C ⥤ Center C} [∀ X, (T.obj X).Monoidal]
    {J : C ⥤ Center C} [J.Monoidal] {E : B ⥤ BraidedAut k C}
    (s : SectionIso T J E) {F : A ⥤ B} {D : A ⥤ BraidedAut k C} (i : D ≅ F ⋙ E)

/-- Evaluate the section using an isomorphic presentation of the action. -/
def onAction (X : A) : (action D).obj X ⋙ J ⋙ T.obj (F.obj X) ≅ J :=
  Functor.isoWhiskerRight ((forget k C).mapIso (i.app X)) (J ⋙ T.obj (F.obj X)) ≪≫
    s.iso (F.obj X)

instance onAction_monoidal (X : A) : (s.onAction i X).hom.IsMonoidal := by
  simp only [onAction, Iso.trans_hom, Functor.isoWhiskerRight_hom, Functor.mapIso_hom]
  infer_instance

variable [MonoidalCategory A] [MonoidalCategory B] [E.Monoidal] [F.Monoidal] [D.Monoidal]
    [i.hom.IsMonoidal] {S : FusionCenter.CoherentTransport T}

/-- The prescribed action tensorator agrees on the section with the map
realized by a product of sectors. -/
theorem onAction_mul (h : S.Matches s) (X Y : A) (Z : C) :
    ((S.mul (F.obj X) (F.obj Y)).hom ≫ T.map (μ F X Y)).app
        (J.obj (((action D).obj X).obj (((action D).obj Y).obj Z))) ≫
      (T.obj (F.obj (X ⊗ Y))).map (J.map ((actionMul D X Y).hom.app Z)) ≫
        (s.onAction i (X ⊗ Y)).hom.app Z =
      (T.obj (F.obj Y)).map ((s.onAction i X).hom.app (((action D).obj Y).obj Z)) ≫
        (s.onAction i Y).hom.app Z := by
  let η := Functor.whiskerRight i.hom (forget k C)
  let f := μ F X Y
  refine section_square_of_change J (s.iso (F.obj X)) (s.iso (F.obj Y))
    (s.iso (F.obj (X ⊗ Y))) (S.mul (F.obj X) (F.obj Y) ≪≫ T.mapIso (asIso f))
    ((actionMul E (F.obj X) (F.obj Y)).hom ≫ (action E).map f) (actionMul D X Y).hom
    (η.app X) (η.app Y) (η.app (X ⊗ Y)) (h.mul_hom f) ?_ Z
  intro U
  have q := NatTrans.IsMonoidal.tensor (τ := i.hom) X Y
  rw [comp_μ, ← Category.assoc] at q
  have w := NatTrans.congr_app (congrArg (forget k C).map q.symm) U
  rw [Functor.map_comp, NatTrans.comp_app, Functor.map_comp, NatTrans.comp_app,
    Functor.map_comp, NatTrans.comp_app, Category.assoc] at w
  rw [← Category.assoc]
  exact w

end BraidedAut.SectionIso

end CatLib
