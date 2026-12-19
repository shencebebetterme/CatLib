/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:57:38 +08:00
-/
module

public import CatLib.Models.SlTwo.TadpoleLink

/-! # The matched translation preserves coevaluation and evaluation -/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Tadpole
open CategoryTheory MonoidalCategory TensorLink
open scoped Classical
set_option maxHeartbeats 1500000
variable {r : ℕ}
local notation "J" => Fin (r+1)
open Category Limits MonoidalPreadditive
set_option synthInstance.maxSize 4096
set_option backward.defeqAttrib.useBackward true
variable {k : Type} [Field k] [IsAlgClosed k]
    {C : Type*} [Category.{0} C] [FusionCategory k C] {X : C} (G : Graph k r X)
variable {D : Type*} [Category.{0} D] [FusionCategory k D] {Y : D}
    [ExactPairing X X] [ExactPairing Y Y] {G} {H : Graph k r Y}
    (B : Edges G) (T : Edges H)
variable (F : C ⥤ D) [F.Additive] (e : ∀ i, H.obj i ≅ F.obj (G.obj i))
    (s : Fin (r+1) → Fin (r+1) → kˣ)
set_option backward.isDefEq.respectTransparency false

omit [ExactPairing X X] [ExactPairing Y Y] in
theorem pair_test {A A' : C} {U U' : D} (L : TensorLink F A U) (M : TensorLink F A' U')
    (f : A ⟶ A') (g : U ⟶ U') (h : ∀ i, F.obj (G.obj i) ◁ g ≫ (M.app (G.obj i)).hom =
    (L.app (G.obj i)).hom ≫ F.map (G.obj i ◁ f)) : L.Pairs M f g := by
  intro Z
  apply Semisimple.map_ext_simple (F ⋙ tensorRight U) (IsMultifusionCategory.semisimple (k := k) Z)
  intro j a
  obtain ⟨i,rfl⟩ := G.label.surjective j
  change F.map a ▷ U ≫ _ = F.map a ▷ U ≫ _
  rw [← whisker_exchange_assoc,M.natural,L.natural_assoc,← assoc,h,assoc,← F.map_comp,
    ← F.map_comp,whisker_exchange]

namespace Edges

theorem proj_ext (i : J) {W : D} {f g : W ⟶ F.obj ((G.obj i ⊗ X) ⊗ X)}
    (h : ∀ j, step i j ≠ 0 → f ≫ F.map (B.v i j ▷ X) = g ≫ F.map (B.v i j ▷ X)) :
    f = g := by
  have m := congrArg (fun a => F.map (a ▷ X)) (B.total i)
  rw [id_whiskerRight,F.map_id,sum_whiskerRight,F.map_sum] at m
  rw [← comp_id f,← comp_id g,← m,Preadditive.comp_sum,Preadditive.comp_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases z : step i j = 0
  · simp [(B.zero i j z).1]
  rw [comp_whiskerRight,F.map_comp,← assoc,← assoc,h j z]

theorem inc_ext (i : J) {W : D} {f g : (H.obj i ⊗ Y) ⊗ Y ⟶ W}
    (h : ∀ j, step i j ≠ 0 → T.u i j ▷ Y ≫ f = T.u i j ▷ Y ≫ g) :
    f = g := by
  rw [← id_comp f,← id_comp g,← id_whiskerRight,← T.total i,sum_whiskerRight,
    Preadditive.sum_comp,Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  by_cases z : step i j = 0
  · simp [(T.zero i j z).1]
  rw [comp_whiskerRight,assoc,assoc,h j z]

variable [F.Linear k] {P : TensorLink F X Y}
    (l : ∀ i, (e i).hom ▷ Y ≫ (P.app (G.obj i)).hom = B.forward T F e s i)
    (w : Matched B T s)
include l w

theorem sends_cup (i : J) :
    cup (H.obj i) Y ≫ B.forward T F e s i ▷ Y ≫ (P.app (G.obj i ⊗ X)).hom =
      (e i).hom ≫ F.map (cup (G.obj i) X) := by
  apply B.proj_ext F i
  intro j z
  rw [assoc,assoc,← P.natural,← comp_whiskerRight_assoc,B.forward_proj,
    MonoidalLinear.smul_whiskerRight,comp_whiskerRight,Linear.smul_comp,Linear.comp_smul,
    assoc,l,← assoc,T.cup_proj,Linear.smul_comp,inc_forward,assoc,← F.map_comp,
    B.cup_proj,F.map_smul,Linear.comp_smul,w i j z,smul_smul,smul_smul]
  congr 1
  ring

theorem sends_cap (i : J) :
    B.forward T F e s i ▷ Y ≫ (P.app (G.obj i ⊗ X)).hom ≫ F.map (cap (G.obj i) X) =
      cap (H.obj i) Y ≫ (e i).hom := by
  apply T.inc_ext i
  intro j z
  rw [← comp_whiskerRight_assoc,B.inc_forward,MonoidalLinear.smul_whiskerRight,
    comp_whiskerRight,Linear.smul_comp,assoc,P.natural_assoc,← F.map_comp,B.inc_cap,
    F.map_smul,Linear.comp_smul,Linear.comp_smul,← assoc,l,forward_proj,← assoc,
    T.inc_cap,Linear.smul_comp,smul_smul,smul_smul,w j i (by rwa [step_symm])]
  congr 1
  field_simp


theorem dual : P.Dual := by
  constructor
  · apply pair_test (G := G)
    intro i
    apply (cancel_epi ((ρ_ (H.obj i)).inv ≫ (e i).hom ▷ (𝟙_ D))).mp
    apply (cancel_mono (F.map (α_ (G.obj i) X X).inv)).mp
    simp only [mul,unit,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,
      whiskerRightIso_hom,assoc]
    rw [← F.map_comp,Iso.hom_inv_id,F.map_id,comp_id,
      ← whisker_exchange_assoc,associator_inv_naturality_left_assoc,
      ← comp_whiskerRight_assoc,l,rightUnitor_naturality_assoc,Iso.inv_hom_id_assoc,
      ← F.map_comp,← F.map_comp]
    simpa only [cup,assoc,F.map_comp] using B.sends_cup T F e s l w i
  · apply pair_test (G := G)
    intro i
    apply (cancel_epi (((e i).hom ▷ Y) ▷ Y ≫ (α_ _ _ _).hom)).mp
    apply (cancel_mono (F.map (ρ_ (G.obj i)).hom)).mp
    simp only [mul,unit,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,
      whiskerRightIso_hom,assoc]
    rw [← F.map_comp,Iso.inv_hom_id,F.map_id,comp_id,
      Iso.hom_inv_id_assoc,← comp_whiskerRight_assoc,l,
      associator_naturality_left_assoc,← whisker_exchange_assoc,rightUnitor_naturality]
    simpa only [cap,assoc,F.map_comp] using (B.sends_cap T F e s l w i).symm

end Edges

end CatLib.SlTwo.Tadpole
