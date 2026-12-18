/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:42:59 +08:00
-/
module

public import CatLib.FusionCategory.Center.NondegeneratePairs
public import CatLib.CategoryTheory.Monoidal.Isomorphic
public import CatLib.TensorCategory.BraidedAutoequivalence

/-! # The two inductions determine a braided comparison -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.InductionComparison
open CategoryTheory MonoidalCategory Category Functor.LaxMonoidal
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C] (J : Center C ⥤ Center D) [J.Monoidal]
local notation "P" => Center.ofBraided C
local notation "N" => reverseBraided (A := C)
local notation "U" => Center.forget D
local notation "Pos" => (P) ⋙ J ⋙ (U)
local notation "H" => (N) ⋙ J ⋙ (U)
set_option quotPrecheck false
local notation "L" X => J.obj ((P).obj X)
local notation "R" X => J.obj ((N).obj X)
variable (rev : ∀ Z W, μ J Z W ≫ J.map (β_ Z W).hom =
  (β_ (J.obj W) (J.obj Z)).inv ≫ μ J W Z)

omit [BraidedCategory C] in
include rev in
private theorem rev_inv (Z W : Center C) :
    μ J Z W ≫ J.map (β_ W Z).inv = (β_ (J.obj Z) (J.obj W)).hom ≫ μ J W Z := by
  rw [← cancel_epi (β_ (J.obj Z) (J.obj W)).inv,← assoc,← rev,assoc,← J.map_comp,
    Iso.hom_inv_id,J.map_id,comp_id,Iso.inv_hom_id_assoc]

include rev in
private theorem positive (X Y : C) :
    μ (Pos) X Y ≫ (Pos).map (β_ X Y).hom =
      ((L Y).2.β (L X).1).inv ≫ μ (Pos) Y X := by
  let := reverseBraiding (Center D)
  let : J.Braided := { braided := rev }
  have t := congrArg Center.Hom.f (Functor.LaxBraided.braided (F := (P) ⋙ J) X Y)
  change _ = (Center.braiding (L Y) (L X)).inv.f ≫ _ at t
  rw [show (Center.braiding (L Y) (L X)).inv.f = ((L Y).2.β (L X).1).inv from
    IsIso.Iso.inv_hom _] at t
  simpa only [comp_μ,Center.forget_μ,id_comp,Functor.comp_map,Center.forget_map,
    Center.comp_f,Functor.comp_obj,assoc] using t

include rev in
private theorem negative (X Y : C) :
    μ (H) X Y ≫ (H).map (β_ X Y).hom =
      ((R X).2.β (R Y).1).hom ≫ μ (H) Y X := by
  let := reverseBraiding (Center D)
  let : J.Braided := { braided := rev }
  have b : μ ((N) ⋙ J) X Y ≫ ((N) ⋙ J).map (β_ X Y).hom =
      (Center.braiding (R X) (R Y)).hom ≫ μ ((N) ⋙ J) Y X := by
    have t : μ ((N) ⋙ J) Y X ≫ ((N) ⋙ J).map (β_ X Y).inv =
        (Center.braiding (R X) (R Y)).inv ≫ μ ((N) ⋙ J) X Y := by
      let := reverseBraiding C
      exact Functor.LaxBraided.braided (F := Center.ofBraided C ⋙ J) Y X
    rw [← cancel_epi (Center.braiding (R X) (R Y)).inv,← assoc,← t,assoc,
      ← Functor.map_comp,Iso.inv_hom_id,CategoryTheory.Functor.map_id,comp_id,Iso.inv_hom_id_assoc]
  have t := congrArg Center.Hom.f b
  simp only [comp_μ,Center.forget_μ,id_comp,Functor.comp_map,Center.forget_map,
    Center.comp_f,Functor.comp_obj,assoc] at t ⊢
  exact t

include rev in
private theorem mixed (X Y : C) :
    ((L Y).2.β (R X).1).inv = ((R X).2.β (L Y).1).hom := by
  have b : (β_ ((N).obj X) ((P).obj Y)).hom = (β_ ((P).obj Y) ((N).obj X)).inv := by
    apply Center.ext
    exact (IsIso.Iso.inv_hom _).symm
  have t := rev ((N).obj X) ((P).obj Y)
  rw [b,rev_inv J rev,cancel_mono] at t
  exact (show (Center.braiding (L Y) (R X)).inv.f = ((L Y).2.β (R X).1).inv from
    IsIso.Iso.inv_hom _).symm.trans (congrArg Center.Hom.f t.symm)

include rev in
private theorem exchange {X Y A B : C} (f : (L X).1 ⟶ (R A).1) (g : (L Y).1 ⟶ (R B).1) :
    ((L Y).2.β (L X).1).inv ≫ (g ⊗ₘ f) = (f ⊗ₘ g) ≫ ((R A).2.β (R B).1).hom := by
  have e : ((L Y).2.β (L X).1).inv ≫ (L Y).1 ◁ f =
      f ▷ (L Y).1 ≫ ((L Y).2.β (R A).1).inv := by
    rw [Iso.inv_comp_eq,← assoc,← (L Y).2.naturality,assoc,Iso.hom_inv_id,comp_id]
  rw [tensorHom_def',MonoidalCategory.tensorHom_def,← assoc,e,mixed J rev,assoc,assoc,
    (R A).2.naturality]


include rev in
/-- A monoidal comparison between the two induced functors is necessarily
braided if negative induction is faithful. -/
theorem comparison_braided [Functor.Faithful (H)] (T : C ⥤ C) [T.Monoidal]
    (m : MonoidallyIsomorphic (Pos) (T ⋙ H)) (X Y : C) :
    μ T X Y ≫ T.map (β_ X Y).hom = (β_ (T.obj X) (T.obj Y)).hom ≫ μ T Y X := by
  obtain ⟨i,hi⟩ := m
  have b : μ (T ⋙ H) X Y ≫ (T ⋙ H).map (β_ X Y).hom =
      ((R (T.obj X)).2.β (R (T.obj Y)).1).hom ≫ μ (T ⋙ H) Y X := by
    apply (cancel_epi (i.hom.app X ⊗ₘ i.hom.app Y)).mp
    have e := exchange J rev (X := X) (Y := Y) (A := T.obj X) (B := T.obj Y)
      (i.hom.app X) (i.hom.app Y)
    rw [← NatTrans.IsMonoidal.tensor_assoc,← i.hom.naturality,← assoc,positive J rev,assoc,
      NatTrans.IsMonoidal.tensor,← assoc,e,assoc]
  apply (H).map_injective
  rw [← cancel_epi (μ (H) (T.obj X) (T.obj Y)),Functor.map_comp,Functor.map_comp,
    ← assoc,← assoc,negative J rev,assoc]
  simp only [comp_μ,Functor.comp_map,assoc] at b ⊢
  exact b


include rev in
/-- When both induction functors are equivalences, their quotient gives
the braided autoequivalence of Davydov–Nikshych (23). -/
theorem exists_boundary (k : Type*) [CommRing k] [Preadditive C] [Preadditive D]
    [Linear k C] [Linear k D] [Functor.Additive (Pos)] [Functor.Additive (H)]
    [Functor.Linear k (Pos)] [Functor.Linear k (H)]
    [Functor.IsEquivalence (Pos)] [Functor.IsEquivalence (H)] :
    ∃ T : LinearBraidedEquivalence k C C,
      MonoidallyIsomorphic (Pos) (T.equiv.functor ⋙ H) := by
  let e := (H).asEquivalence
  let : e.functor.Monoidal := show (Functor.Monoidal (H)) from inferInstance
  let : e.functor.Additive := show (Functor.Additive (H)) from inferInstance
  let : e.functor.Linear k := show (Functor.Linear k (H)) from inferInstance
  let := e.inverseMonoidal
  let t := (Pos).asEquivalence.trans e.symm
  let : t.functor.Monoidal := show (Functor.Monoidal ((Pos) ⋙ e.inverse)) from inferInstance
  have m : MonoidallyIsomorphic (Pos) (t.functor ⋙ H) := by
    exact (MonoidallyIsomorphic.rightUnitor (Pos)).symm.trans
      (((MonoidallyIsomorphic.counit e).symm.whiskerLeft (Pos)).trans
        (MonoidallyIsomorphic.assoc (Pos) e.inverse e.functor).symm)
  let : t.functor.Braided := { braided := comparison_braided J rev _ m }
  let : t.functor.Additive := show (Functor.Additive ((Pos) ⋙ e.inverse)) from inferInstance
  let : t.functor.Linear k := show (Functor.Linear k ((Pos) ⋙ e.inverse)) from inferInstance
  exact ⟨⟨t⟩,m⟩

end CatLib.FusionCenter.InductionComparison
