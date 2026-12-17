/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:41:10 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.Bracketings

/-! # The vacuum and the two unit channels -/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo.Summand
open CategoryTheory MonoidalCategory Functor.Monoidal Functor.LaxMonoidal
open Functor.OplaxMonoidal Weight CatLib.Recoupling
set_option maxHeartbeats 900000

variable {k : Type} [Field k] [CharZero k] {q : k} (hq : IsPrimitiveRoot q 8) (a : Weight)
local notation "Q" => Quotient hq
local notation "R" => quantumRecoupling hq
local notation "F" => Equivalence.functor (comparison hq)
local notation "C" => coordinates hq

def vacuumIso : 𝟙_ Q ≅ V hq vacuum :=
  (F).preimageIso ((εIso (F)).symm ≪≫ ((C) vacuum).symm)

theorem map_vacuumIso :
    ε (F) ≫ (F).map (vacuumIso hq).hom ≫ ((C) vacuum).hom = 𝟙 _ := by
  simp only [vacuumIso, Functor.preimageIso_hom, Functor.map_preimage]
  let i : (F).obj (V hq vacuum) ≅ 𝟙_ (Reduced hq) := (C) vacuum
  change ε (F) ≫ (η (F) ≫ i.inv) ≫ i.hom = 𝟙 _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, ε_η]

private theorem leftVertex :
    (R).vertex (label vacuum) (label a) (label a) =
      (λ_ ((R).simpleLine (label a))).inv := by
  apply FusionChannels.from_line_ext
  rw [FusionMultiplicity.Rules.Recoupling.vertex, FusionMultiplicity.Rules.vertex_generator]
  rfl

private theorem rightVertex :
    (R).vertex (label a) (label vacuum) (label a) =
      (ρ_ ((R).simpleLine (label a))).inv := by
  apply FusionChannels.from_line_ext
  rw [FusionMultiplicity.Rules.Recoupling.vertex, FusionMultiplicity.Rules.vertex_generator]
  rfl

theorem embed_vacuum_left :
    embed hq vacuum a a = (λ_ (V hq a)).inv ≫ (vacuumIso hq).hom ▷ V hq a := by
  apply_fun mapVertex (F) ((C) vacuum) ((C) a) ((C) a) using by
    intro f g h
    apply (F).map_injective
    unfold mapVertex at h
    simpa only [cancel_epi, cancel_mono, ← Category.assoc] using h
  rw [map_embed, leftVertex, mapVertex, (F).map_comp, map_leftUnitor_inv, map_whiskerRight]
  simp only [Category.assoc, μ_δ_assoc, whiskerRight_comp_tensorHom, map_vacuumIso]
  have aux {X Y : Reduced hq} (i : X ≅ Y) :
      (λ_ Y).inv = i.inv ≫ (λ_ X).inv ≫ (𝟙 _ ⊗ₘ i.hom) := by
    rw [id_tensorHom, ← leftUnitor_inv_naturality, Iso.inv_hom_id_assoc]
  exact aux ((C) a)

theorem embed_vacuum_right :
    embed hq a vacuum a = (ρ_ (V hq a)).inv ≫ V hq a ◁ (vacuumIso hq).hom := by
  apply_fun mapVertex (F) ((C) a) ((C) vacuum) ((C) a) using by
    intro f g h
    apply (F).map_injective
    unfold mapVertex at h
    simpa only [cancel_epi, cancel_mono, ← Category.assoc] using h
  rw [map_embed, rightVertex, mapVertex, (F).map_comp, map_rightUnitor_inv, map_whiskerLeft]
  simp only [Category.assoc, μ_δ_assoc, whiskerLeft_comp_tensorHom, map_vacuumIso]
  have aux {X Y : Reduced hq} (i : X ≅ Y) :
      (ρ_ Y).inv = i.inv ≫ (ρ_ X).inv ≫ (i.hom ⊗ₘ 𝟙 _) := by
    rw [tensorHom_id, ← rightUnitor_inv_naturality, Iso.inv_hom_id_assoc]
  exact aux ((C) a)

end CatLib.VerlindeTwo.Summand
