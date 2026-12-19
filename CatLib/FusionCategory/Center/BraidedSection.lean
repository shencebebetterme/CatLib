/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:07:42 +08:00
-/
module

public import CatLib.FusionCategory.Center.ExchangeSections

/-! # Uniqueness of the braided lift of an equivalence to the center -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Category Functor.LaxMonoidal
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
open BraidedAutEquivClass
open RelativeCenter
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C]
local notation "P" => Center.ofBraided C
local notation "N" => reverseBraided (A := C)
local notation "U" => Center.forget D

section Lift
variable (L : C ⥤ Center D) [L.Braided] [(L ⋙ Center.forget D).IsEquivalence]
local notation "K" => L ⋙ U

def sectionComparison (X : C) : (mapEquivalence (K)).obj ((P).obj X) ≅ L.obj X := by
  refine @Center.isoMk _ _ _ _ _ ⟨𝟙 _,comm_of_image (K)
    (X := (mapEquivalence (K)).obj ((P).obj X)) (Y := L.obj X) _ ?_⟩ (inferInstance : IsIso (𝟙 _))
  intro Y
  rw [id_whiskerRight,whiskerLeft_id,id_comp,comp_id,mapEquivalence_crossing]
  have t := congrArg Center.Hom.f (Functor.LaxBraided.braided (F := L) X Y)
  have b : μ (K) X Y ≫ (K).map (β_ X Y).hom = ((L.obj X).2.β ((K).obj Y)).hom ≫ μ (K) Y X := by
    change (𝟙 _ ≫ (μ L X Y).f) ≫ (L.map (β_ X Y).hom).f = _ ≫ 𝟙 _ ≫ (μ L Y X).f
    rw [id_comp,id_comp]
    exact t
  change _ = μ (K) X Y ≫ (K).map (β_ X Y).hom ≫ Functor.OplaxMonoidal.δ (K) Y X
  rw [← assoc,b,assoc,Functor.Monoidal.μ_δ]
  exact (Category.comp_id _).symm

theorem braided_section :
    MonoidallyIsomorphic ((P) ⋙ mapEquivalence (K)) L := by
  let i : (P) ⋙ mapEquivalence (K) ≅ L := NatIso.ofComponents (sectionComparison L)
    fun f => Center.ext _ _ ((comp_id (L.map f).f).trans (id_comp _).symm)
  refine ⟨i,isMonoidal_of_tensor i.hom fun X Y => Center.ext _ _ ?_⟩
  change ((𝟙 _ ≫ 𝟙 _ ≫ (μ L X Y).f) ≫ (L.map (𝟙 _)).f) ≫ 𝟙 _ =
    (𝟙 _ ⊗ₘ 𝟙 _) ≫ (μ L X Y).f
  rw [L.map_id,Center.id_f,id_tensorHom_id,id_comp,id_comp,comp_id,comp_id,id_comp]

end Lift

variable (J : Center C ⥤ Center D) [J.Monoidal]
  (rev : ∀ Z W, μ J Z W ≫ J.map (β_ Z W).hom =
    (β_ (J.obj W) (J.obj Z)).inv ≫ μ J W Z)

omit [BraidedCategory C] in
include rev in
theorem map_reverse_inv (Z W : Center C) :
    μ J Z W ≫ J.map (β_ W Z).inv = (β_ (J.obj Z) (J.obj W)).hom ≫ μ J W Z := by
  rw [← cancel_epi (β_ (J.obj Z) (J.obj W)).inv,← assoc,← rev,assoc,← J.map_comp,
    Iso.hom_inv_id,J.map_id,comp_id,Iso.inv_hom_id_assoc]

@[instance_reducible] def compose_reversing {A : Type*} [Category* A] [MonoidalCategory A]
    [BraidedCategory A] (F : A ⥤ Center C) [F.Monoidal]
    (r : ∀ X Y, μ F X Y ≫ F.map (β_ X Y).hom =
      (β_ (F.obj Y) (F.obj X)).inv ≫ μ F Y X)
    (q : ∀ Z W, μ J Z W ≫ J.map (β_ Z W).hom =
      (β_ (J.obj W) (J.obj Z)).inv ≫ μ J W Z) : (F ⋙ J).Braided where
  braided X Y := by
    simp only [comp_μ,Functor.comp_obj,Functor.comp_map,assoc]
    rw [← J.map_comp,r,J.map_comp,← assoc,map_reverse_inv J q,assoc]

include rev in
theorem negative_section [Functor.IsEquivalence (((N) ⋙ J) ⋙ U)] :
    MonoidallyIsomorphic ((P) ⋙ mapEquivalence (((N) ⋙ J) ⋙ U)) ((N) ⋙ J) := by
  let : ((N) ⋙ J).Braided := compose_reversing J (N) (by
    intro X Y
    apply Center.ext
    change 𝟙 _ ≫ (β_ X Y).hom = (Center.braiding ((N).obj Y) ((N).obj X)).inv.f ≫ 𝟙 _
    rw [id_comp,comp_id]
    exact (IsIso.Iso.inv_hom (β_ X Y).symm).symm) rev
  exact braided_section ((N) ⋙ J)

end CatLib.FusionCenter
