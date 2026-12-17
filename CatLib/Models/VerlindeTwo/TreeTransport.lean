/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:35:03 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.TensorNormalization
public import CatLib.FusionCategory.FusionMultiplicity.VertexTransport

/-! # Transporting the quantum channels and fusion trees -/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo.Summand
open CategoryTheory Limits MonoidalCategory Functor.OplaxMonoidal CatLib.Recoupling
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {k : Type} [Field k] [CharZero k] {q : k} (hq : IsPrimitiveRoot q 8)
    (a b c d e u v : Weight)
local notation "R" => quantumRecoupling hq
local notation "F" => Equivalence.functor (comparison hq)
local notation "C" => coordinates hq

/-- The trivalent inclusion as a morphism into the tensor product. -/
def embed : V hq c ⟶ V hq a ⊗ V hq b :=
  channelInc hq a b c ≫ (tensorPair hq a b).inv

def extract : V hq a ⊗ V hq b ⟶ V hq c :=
  (tensorPair hq a b).hom ≫ channelProj hq a b c

theorem embed_extract (h : channel a b c) :
    embed hq a b c ≫ extract hq a b c = 𝟙 _ := by
  simp [embed, extract, channel_retract hq a b c h]

theorem embed_extract_off (h : c ≠ d) :
    embed hq a b c ≫ extract hq a b d = 0 := by
  simp [embed, extract, channel_orthogonal hq a b c d h]

theorem total : ∑ i : Weight, extract hq a b i ≫ embed hq a b i = 𝟙 _ := by
  simp only [extract, embed, Category.assoc]
  rw [← Preadditive.comp_sum]
  simp only [← Category.assoc, ← Preadditive.sum_comp, channel_total]
  simp

/-- Our basis choice has exactly the normalization of the quantum recoupling. -/
theorem map_embed :
    mapVertex (F) ((C) a) ((C) b) ((C) c) (embed hq a b c) =
      (R).vertex (label a) (label b) (label c) := by
  by_cases h : channel a b c
  · have m : (F).map (tensorPair hq a b).inv ≫ δ (F) (V hq a) (V hq b) ≫
        (((C) a).hom ⊗ₘ ((C) b).hom) = (pairCoordinates hq a b).hom := by
      rw [tensorPair]
      simp
    rw [mapVertex, embed, Functor.map_comp, Category.assoc, m,
      pairCoordinates_inclusion hq a b c h, Iso.inv_hom_id_assoc]
  have z : ¬ (TambaraYamagami.rules (ZMod 2)).allows (label a) (label b) (label c) () := by
    simpa [TambaraYamagami.rules, channel_iff] using h
  rw [FusionMultiplicity.Rules.Recoupling.vertex, FusionMultiplicity.Rules.vertex_eq_zero _ _ _ _ _ z]
  simp [embed, channelInc_zero hq a b c h, mapVertex]

def weights : Weight ≃ TambaraYamagami.Label (ZMod 2) :=
  ⟨label, weight, weight_label, label_weight⟩

/-- Expansion of the transported associator in the quantum inclusions. -/
theorem embed_assoc :
    embed hq u c d ≫ embed hq a b u ▷ V hq c ≫ (α_ (V hq a) (V hq b) (V hq c)).hom =
      ∑ v : Weight, (R).coeff (label a) (label b) (label c) (label d) (label u) (label v) •
        (embed hq a v d ≫ V hq a ◁ embed hq b c v) := by
  apply_fun mapTree (F) ((C) a) ((C) b) ((C) c) ((C) d) using by
    intro f g h
    apply (F).map_injective
    unfold mapTree at h
    simpa only [cancel_epi, cancel_mono, ← Category.assoc] using h
  rw [mapTree_left _ _ _ _ _ ((C) u), mapTree_sum]
  have right (v : Weight) := mapTree_right (F) ((C) a) ((C) b) ((C) c) ((C) d)
    ((C) v) (embed hq a v d) (embed hq b c v)
  simp only [right, map_embed]
  rw [FusionMultiplicity.Rules.Recoupling.vertex_assoc, ← weights.sum_comp]
  rfl

end CatLib.VerlindeTwo.Summand
