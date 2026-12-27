/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:04:17 +08:00
-/
module

public import CatLib.FusionCategory.Morita.BrauerPicardPairing
public import CatLib.FusionCategory.Morita.TripleComparison

/-!
# Coherence of balanced products in the Brauer–Picard groupoid

Commutativity of the binary and ternary diagrams in the groupoid
detects bimodule maps of universal pairings and balanced reassociations,
including both outer actions.

See quantum-topology R1248 (4934c65), copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.BrauerPicard
open CategoryTheory MonoidalCategory BraidedEquivalenceGroupoid
open Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    {M N P M' N' P' Q L R : BrauerPicard k C}
local notation "𝒯" => transportFunctor k C

/-- The tensor on arrows is the map induced by both input equivalences.
The target pairing can be independent of the prescribed tensor. -/
theorem isProductMap_iff (T : Pairing M N P) (U : Pairing M' N' P')
    (e : BimoduleCategoryEquivalence C C M.val.carrier M'.val.carrier)
    (d : BimoduleCategoryEquivalence C C N.val.carrier N'.val.carrier)
    (b : BimoduleCategoryEquivalence C C P.val.carrier P'.val.carrier) :
    T.IsProductMap U e d b ↔
      ofProduct T ≫ ofEquivalence b = (ofEquivalence e ⊗ₘ ofEquivalence d) ≫ ofProduct U := by
  let := M.val.functor_linear M'.val e.functor
  let := N.val.functor_linear N'.val d.functor
  let := P.val.functor_linear P'.val b.functor
  refine ((realizes_multiplication T).change_iff (realizes_multiplication U) P'.property
    (M.property.translation.changeIso M'.property.translation e)
    (N.property.translation.changeIso N'.property.translation d)
    (P.property.translation.changeIso P'.property.translation b) e d b
    (M.property.translation.changeIso_preservedBy M'.property.translation e)
    (N.property.translation.changeIso_preservedBy N'.property.translation d)
    (P.property.translation.changeIso_preservedBy P'.property.translation b)).trans ?_
  rw [← (𝒯).map_injective.eq_iff,← cancel_epi (μ (𝒯) M N),Functor.map_comp,
    Functor.map_comp,map_ofProduct_assoc,← μ_natural_assoc,map_ofProduct,
    tensorHom_def_assoc]
  exact ⟨fun h => hom_ext fun Z => NatTrans.congr_app h Z,fun h => congrArg natTrans h⟩

theorem tensorHom_iff_isProductMap
    (e : BimoduleCategoryEquivalence C C M.val.carrier M'.val.carrier)
    (d : BimoduleCategoryEquivalence C C N.val.carrier N'.val.carrier)
    (b : BimoduleCategoryEquivalence C C (M ⊗ N).val.carrier (M' ⊗ N').val.carrier) :
    ofEquivalence e ⊗ₘ ofEquivalence d = ofEquivalence b ↔
      (relativeProduct M N).IsProductMap (relativeProduct M' N') e d b := by
  rw [isProductMap_iff,ofProduct_relativeProduct,ofProduct_relativeProduct,
    Category.id_comp,Category.comp_id,eq_comm]

/-- The associator square for four prescribed pairing classes is precisely
the criterion for a balanced isomorphism of the two triple products. -/
theorem reassociation_iff (U : Pairing M N L) (V : Pairing L Q P)
    (W : Pairing N Q R) (S : Pairing M R P) :
    (∃ e : U.tensor.obj.tripleLeft V.tensor.obj ≅ W.tensor.obj.tripleRight S.tensor.obj,
      BalancedBifunctor.IsReassociation U.outer V.outer W.outer S.outer e) ↔
      ofProduct U ▷ Q ≫ ofProduct V = (α_ M N Q).hom ≫ M ◁ ofProduct W ≫ ofProduct S := by
  refine ((realizes_multiplication U).reassociation_iff (realizes_multiplication V)
    (realizes_multiplication W) (realizes_multiplication S) P.property).trans ?_
  rw [← (𝒯).map_injective.eq_iff,← cancel_epi (μ (𝒯) (M ⊗ N) Q),
    ← cancel_epi (μ (𝒯) M N ▷ (𝒯).obj Q),
    Functor.map_comp,Functor.map_comp,Functor.map_comp,associativity_assoc,
    ← μ_natural_left_assoc,← μ_natural_right_assoc,← comp_whiskerRight_assoc,
    ← whiskerLeft_comp_assoc,map_ofProduct,map_ofProduct,map_ofProduct,map_ofProduct]
  constructor
  · intro h
    apply hom_ext
    intro Z
    change _ = 𝟙 _ ≫ _
    rw [Category.id_comp]
    exact h Z
  · intro h Z
    have t := NatTrans.congr_app (congrArg natTrans h) Z
    change _ = 𝟙 _ ≫ _ at t
    rw [Category.id_comp] at t
    exact t

end CatLib.BrauerPicard
