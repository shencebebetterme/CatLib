/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:33:10 +08:00
-/
module

public import CatLib.TensorCategory.Module.RegularTransport
public import CatLib.FusionCategory.Grading.ProductComparison
public import CatLib.CategoryTheory.Monoidal.Twisting.Square
public import CatLib.CategoryTheory.Monoidal.Twisting.Unital

/-! # Inverse neutral comparisons and changes of the base -/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor.RegularMap
open CategoryTheory MonoidalCategory Functor.LaxMonoidal TensorReassociation Twisting
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]
    {e : A ⥤ B} [e.Monoidal] [e.IsEquivalence]
    {T : BalancedBifunctor A A A A} {S : BalancedBifunctor B B B B}
    {t : T.OuterActions A A} {s : S.OuterActions B B}
    {a : T.tripleLeft T ≅ T.tripleRight T} {b : S.tripleLeft S ≅ S.tripleRight S}
    (j : RegularMap e t s)
local notation "U" => T.atUnit.asEquivalence
local notation "V" => S.atUnit.asEquivalence

/-- On the reassociated categories the tensorator is the inverse product comparison. -/
def strong (h : j.Intertwines a b) : Strong (reassociation a) (reassociation b) where
  equiv := e.asEquivalence
  comparison := TensorReassociation.Comparison.ofOplax j.app j.natural h

variable [T.atUnit.IsEquivalence] [S.atUnit.IsEquivalence]
    (ha : t.RightCompatible a) (hb : s.RightCompatible b)
    (pa : (reassociation a).PentagonAt (𝟙_ A)) (pb : (reassociation b).PentagonAt (𝟙_ B))
local notation "I" => Comparison.inverse (ha.comparison pa) T.atUnit.asEquivalence.counitIso T.atUnit.asEquivalence.fullyFaithfulFunctor
local notation "J" => Comparison.inverse (hb.comparison pb) S.atUnit.asEquivalence.counitIso S.atUnit.asEquivalence.fullyFaithfulFunctor

/-- The inverse equivalences used by the two neutral markings commute
with the change of base, including their tensor comparisons. -/
theorem inverse_tensor (h : j.Intertwines a b) :
    ∃ i : (U).inverse ⋙ e ≅ e ⋙ (V).inverse, ∀ X Y : A,
      (j.app ((U).inverse.obj X) ((U).inverse.obj Y)).inv ≫
          e.map ((I).μ X Y).hom ≫ i.hom.app (X ⊗ Y) =
        S.toFunctor.map (i.hom.app X ×ₘ i.hom.app Y) ≫
          ((J).μ (e.obj X) (e.obj Y)).hom ≫ (V).inverse.map (μ e X Y) := by
  let f : Strong (reassociation a) (ofMonoidal A) := ⟨U,ha.comparison pa⟩
  let g : Strong (reassociation b) (ofMonoidal B) := ⟨V,hb.comparison pb⟩
  let k : Strong (ofMonoidal A) (ofMonoidal B) :=
    ⟨e.asEquivalence, Twisting.comparison (inferInstanceAs e.Monoidal)⟩
  have w : (f.trans k).Isomorphic ((j.strong h).trans g) := by
    refine ⟨j.atUnitIso, fun X Y => ?_⟩
    change (μ e _ _ ≫ e.map (t.evaluationTensor a X Y).hom) ≫ j.atUnitIso.hom.app _ =
      (j.atUnitIso.hom.app X ⊗ₘ j.atUnitIso.hom.app Y) ≫ (s.evaluationTensor b _ _).hom ≫
        S.atUnit.map (j.app X Y).inv
    apply (cancel_mono (S.atUnit.map (j.app X Y).hom)).mp
    simp only [Category.assoc, ← S.atUnit.map_comp, Iso.inv_hom_id,
      S.atUnit.map_id, Category.comp_id]
    exact j.tensor h X Y
  obtain ⟨i,hi⟩ := Strong.inverse_square w
  refine ⟨i, fun X Y => ?_⟩
  rw [← Category.assoc]
  exact hi X Y


variable {C D : Type*} [Category* C] [Category* D]
    {L : TensorReassociation C} {R : TensorReassociation D}
    {u : A ⥤ C} {v : B ⥤ D} (p : (reassociation a).Comparison L u)
    (q : (reassociation b).Comparison R v)
    (F : C ⥤ D) (m : ∀ X Y, R.tensor (F.obj X) (F.obj Y) ≅ F.obj (L.tensor X Y))

/-- Transport the inverse square through the two fully faithful charts.
Only the tensorators of the outer functor are needed. -/
theorem inverse_chart (h : j.Intertwines a b)
    (w : u ⋙ F ≅ e ⋙ v)
    (hw : ∀ X Y : A, (m (u.obj X) (u.obj Y)).hom ≫ F.map (p.μ X Y).hom ≫
        w.hom.app (T.toFunctor.obj (X,Y)) ≫ v.map (j.app X Y).hom =
      R.map (w.hom.app X) (w.hom.app Y) ≫ (q.μ (e.obj X) (e.obj Y)).hom) :
    ∃ z : ((U).inverse ⋙ u) ⋙ F ≅ e ⋙ (V).inverse ⋙ v, ∀ X Y : A,
      (m (u.obj ((U).inverse.obj X)) (u.obj ((U).inverse.obj Y))).hom ≫
          F.map (((I).comp p).μ X Y).hom ≫ z.hom.app (X ⊗ Y) =
        R.map (z.hom.app X) (z.hom.app Y) ≫
          (((J).comp q).μ (e.obj X) (e.obj Y)).hom ≫
            ((V).inverse ⋙ v).map (μ e X Y) := by
  obtain ⟨i,hi⟩ := j.inverse_tensor ha hb pa pb h
  let l := (U).inverse
  let r := (V).inverse
  refine ⟨CategoryTheory.Functor.isoWhiskerLeft l w ≪≫ CategoryTheory.Functor.isoWhiskerRight i v,
    fun X Y => ?_⟩
  let X' := l.obj X
  let Y' := l.obj Y
  let a' := ((I).μ X Y).hom
  let b' := ((J).μ (e.obj X) (e.obj Y)).hom
  have n : F.map (u.map a') ≫ w.hom.app (l.obj (X ⊗ Y)) =
      w.hom.app (T.toFunctor.obj (X',Y')) ≫ v.map (e.map a') := w.hom.naturality a'
  have z : e.map a' ≫ i.hom.app (X ⊗ Y) =
      (j.app X' Y').hom ≫ S.toFunctor.map (i.hom.app X ×ₘ i.hom.app Y) ≫
        b' ≫ r.map (μ e X Y) := (Iso.inv_comp_eq _).mp (hi X Y)
  change (m _ _).hom ≫ F.map ((p.μ X' Y').hom ≫ u.map a') ≫
      w.hom.app _ ≫ v.map (i.hom.app _) =
    R.map (w.hom.app X' ≫ v.map (i.hom.app X)) (w.hom.app Y' ≫ v.map (i.hom.app Y)) ≫
      ((q.μ _ _).hom ≫ v.map b') ≫ v.map (r.map (μ e X Y))
  erw [F.map_comp,Category.assoc,reassoc_of% n,← v.map_comp,z, v.map_comp,
    reassoc_of% hw,← R.map_comp]
  simp only [Category.assoc, q.natural_assoc, CategoryTheory.Functor.map_comp]
  rfl

end CatLib.BalancedBifunctor.RegularMap
