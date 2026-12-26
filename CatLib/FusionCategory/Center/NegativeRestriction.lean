/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:50:52 +08:00
-/
module

public import CatLib.FusionCategory.Center.Subcategory
public import CatLib.FusionCategory.NondegenerateImage
public import CatLib.FusionCategory.Center.BraidedInduction

/-! # Restriction of a center symmetry to the negative section -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Category Functor.LaxMonoidal
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
open BraidedAutEquivClass
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
local notation "P" => Center.ofBraided C
local notation "N" => reverseBraided (A := C)
local notation "U" => Center.forget C

/-- A family centralizing the positive section lifts through the negative section
by identity maps on underlying objects, compatibly with the tensor structure. -/
theorem negative_lift {A : Type*} [Category* A] [MonoidalCategory A]
    (H : A ⥤ Center C) [H.Monoidal] (h : ∀ X Y, Centralizes (H.obj X) ((P).obj Y)) :
    MonoidallyIsomorphic H ((H ⋙ U) ⋙ N) := by
  let e (X : A) : H.obj X ≅ (N).obj (H.obj X).1 :=
    @Center.isoMk _ _ _ _ _ ⟨𝟙 _,by
      intro Y
      rw [id_whiskerRight,whiskerLeft_id,id_comp,comp_id]
      exact ((centralizes_positive_iff _ _).mp (h X Y)).symm⟩ (inferInstance : IsIso (𝟙 _))
  let i : H ≅ (H ⋙ U) ⋙ N := NatIso.ofComponents e fun f =>
    Center.ext _ _ ((comp_id (H.map f).f).trans (id_comp _).symm)
  refine ⟨i,⟨Center.ext _ _ ?_,fun X Y => Center.ext _ _ ?_⟩⟩
  · change (ε H).f ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ (ε H).f
    simp
  · change (μ H X Y).f ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ ≫ (μ H X Y).f
    simp

variable (F : Center C ⥤ Center C) [F.Braided] [F.IsEquivalence]
  (h : MonoidallyIsomorphic (Center.ofBraided C ⋙ F) (Center.ofBraided C))

/-- Forget the restriction of a center functor to the negative section. -/
abbrev negativeRestriction := ((N) ⋙ F) ⋙ U

include h in
theorem map_negative_of_trivial :
    MonoidallyIsomorphic ((N) ⋙ F) (negativeRestriction F ⋙ N) := by
  apply negative_lift
  intro X Y
  obtain ⟨i,_⟩ := h
  have t : Centralizes ((N).obj X) ((P).obj Y) := (centralizes_positive_iff _ _).mpr rfl
  exact ((centralizes_map_iff F _ _).mpr t).of_epi_right (i.hom.app Y)

include h in
theorem negative_braiding (X Y : C) :
    μ (negativeRestriction F) X Y ≫ (negativeRestriction F).map (β_ X Y).hom =
      (β_ ((negativeRestriction F).obj X) ((negativeRestriction F).obj Y)).hom ≫ μ (negativeRestriction F) Y X := by
  obtain ⟨i,hi⟩ := map_negative_of_trivial F h
  let T := negativeRestriction F
  have b : μ T Y X ≫ T.map (β_ X Y).inv = (β_ (T.obj X) (T.obj Y)).inv ≫ μ T X Y := by
    let := reverseBraiding C
    let : (T ⋙ Center.ofBraided C).LaxBraided := Functor.LaxBraided.ofNatIso i
    have t := congrArg Center.Hom.f (Functor.LaxBraided.braided (F := T ⋙ Center.ofBraided C) Y X)
    simp only [Center.comp_f,comp_μ,Center.ofBraided_μ_f,Functor.comp_map,
      Center.ofBraided_map_f] at t
    change (𝟙 _ ≫ μ T Y X) ≫ T.map (β_ Y X).hom = _ ≫ 𝟙 _ ≫ μ T X Y at t
    rw [id_comp,id_comp] at t
    exact t
  change μ T X Y ≫ T.map (β_ X Y).hom = _ ≫ μ T Y X
  rw [← cancel_epi (β_ (T.obj X) (T.obj Y)).inv,← assoc,← b,assoc,← T.map_comp,
    Iso.inv_hom_id,T.map_id,comp_id,Iso.inv_hom_id_assoc]

variable {k : Type*} [CommSemiring k] [Preadditive C] [MonoidalPreadditive C]
  [Linear k C] [MonoidalLinear k C]

/-- Triviality on the positive copy guarantees an autoequivalence on the negative copy. -/
theorem exists_negative (E : LinearBraidedEquivalence k (Center C) (Center C))
    (t : of E ∈ trivialOn k (Center.ofBraided C)) :
    ∃ T : LinearBraidedEquivalence k C C,
      MonoidallyIsomorphic ((N) ⋙ E.equiv.functor) (T.equiv.functor ⋙ N) := by
  have p := (mem_trivialOn k (Center.ofBraided C) E).mp t
  have q := (mem_trivialOn k (Center.ofBraided C) E.symm).mp
    (by rw [of_symm]; exact Subgroup.inv_mem _ t)
  let ff : (N).FullyFaithful := by
    let := reverseBraiding C
    exact centerOfBraidedFullyFaithful
  let := ff.full
  let := ff.faithful
  let : (N).Additive := ⟨by intros; exact Center.ext _ _ rfl⟩
  let : (N).Linear k := ⟨by intros; exact Center.ext _ _ rfl⟩
  let T := negativeRestriction E.equiv.functor
  have a := map_negative_of_trivial E.equiv.functor p
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,_⟩ := map_negative_of_trivial E.symm.equiv.functor q
  let : T.IsEquivalence := {
    full := Functor.Full.of_comp_faithful_iso i.symm
    faithful := Functor.Faithful.of_comp_iso i.symm
    essSurj := ⟨fun Y => ⟨(negativeRestriction E.symm.equiv.functor).obj Y,⟨
      (Center.forget C).mapIso (E.equiv.functor.mapIso (j.symm.app Y) ≪≫
        E.equiv.counitIso.app ((N).obj Y))⟩⟩⟩ }
  exact ⟨{ equiv := T.asEquivalence
           braided := { (inferInstance : T.Monoidal) with braided := negative_braiding _ p }
           additive := inferInstanceAs T.Additive
           linear := inferInstanceAs (T.Linear k) },i,hi⟩

end CatLib.FusionCenter
