/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:52:20 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardAssociativity
public import CatLib.FusionCategory.Morita.TranslationIsomorphism

/-!
# Vanishing of the third obstruction for a reassociated product

Every fixed choice of relative product pairings realizes monoidal
comparison maps on the center. If it admits a balanced reassociation,
then these comparisons are associative. This argument does not require
the pentagon or a fusion structure on the direct sum.

See Etingof–Nikshych–Ostrik, *Fusion categories and homotopy theory*, §8.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication
open CategoryTheory MonoidalCategory BraidedAutEquivClass
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C] (P : PicardMultiplication k G C)

local notation "R" => P.centerRepresentatives

/-- Pairwise comparison maps with a chosen, possibly reindexed output. -/
private def reindexMap {a b g h : G} (v : (R).F b ⋙ (R).F a ≅ (R).F (a*b))
    (ha : h⁻¹ = a) (hb : g⁻¹ = b) : (R).F g⁻¹ ⋙ (R).F h⁻¹ ≅ (R).F (g*h)⁻¹ := by
  subst a b
  exact v ≪≫ eqToIso (congrArg (R).F (mul_inv_rev g h).symm)

private theorem exists_pair (a b : G) :
    ∃ v : (R).F b ⋙ (R).F a ≅ (R).F (a*b), v.hom.IsMonoidal ∧
      ∀ (g h : G) (ha : h⁻¹ = a) (hb : g⁻¹ = b),
      (P.product g h).Realizes (P.translationFor g) (P.translationFor h)
        (P.translationFor (g*h)) (P.reindexMap v ha hb) := by
  obtain ⟨h,rfl⟩ := inv_surjective a
  obtain ⟨g,rfl⟩ := inv_surjective b
  obtain ⟨v,hv,hc⟩ := (P.product g h).exists_transport_iso (P.hasInverse (g*h))
    (P.translationFor g) (P.translationFor h) (P.translationFor (g*h))
  let e := eqToIso (congrArg (R).F (mul_inv_rev g h).symm)
  have test {x y : G} (p : x = y) : (eqToIso (congrArg (R).F p)).inv.IsMonoidal := by
    subst y
    exact inferInstanceAs (NatTrans.IsMonoidal (𝟙 ((R).F x)))
  let : e.inv.IsMonoidal := test (mul_inv_rev g h).symm
  refine ⟨v ≪≫ e.symm, inferInstanceAs (NatTrans.IsMonoidal (v.hom ≫ e.inv)), ?_⟩
  intro g' h' hg hh
  have e₁ := inv_injective hg
  have e₂ := inv_injective hh
  subst g' h'
  change (P.product g h).Realizes _ _ _ ((v ≪≫ e.symm) ≪≫ e)
  rw [Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
  exact hc

/-- Every multiplication on the pieces gives a system of actual comparison
isomorphisms `T_a ∘ T_b ≅ T_(ab)` realizing its crossings. -/
theorem exists_realized_comparisons :
    ∃ t : P.centerRepresentatives.Comparisons, P.RealizesComparisons t := by
  choose v hv h using P.exists_pair
  exact ⟨{iso := v, monoidal := hv}, fun g j => h j⁻¹ g⁻¹ g j rfl rfl⟩

variable {P} {a : P.Reassociation}

/-- Balanced reassociations give a coherent braided action on the center
even before imposing the pentagon on the homogeneous multiplication. -/
theorem CompatibleReassociation.exists_associative (r : P.CompatibleReassociation a) :
    ∃ t : P.centerRepresentatives.Comparisons, P.RealizesComparisons t ∧ t.Associative := by
  obtain ⟨t,w⟩ := P.exists_realized_comparisons
  exact ⟨t,w,w.associative_iff.mpr r.coherentTranslations⟩

/-- A system of bimodule multiplication functors admitting balanced
reassociation has `O₃ = 0`. -/
theorem CompatibleReassociation.obstruction₃_eq_zero (r : P.CompatibleReassociation a) :
    P.obstruction₃ = 0 := by
  obtain ⟨t,_,h⟩ := r.exists_associative
  exact P.obstruction₃_eq_zero_iff.mpr ⟨t,h⟩

/-- Under existence of universal comparisons for the iterated products,
`O₃` vanishes exactly when the multiplication can be chosen with balanced
reassociations. The pieces and both actions stay fixed. -/
theorem obstruction₃_eq_zero_iff_reassociation_of_comparisons (P : PicardMultiplication k G C)
    (q : ∀ t, (P.realizing t).HasTripleComparisons) :
    P.obstruction₃ = 0 ↔ ∃ (t : P.centerRepresentatives.Comparisons)
      (a : (P.realizing t).Reassociation), (P.realizing t).CompatibleReassociation a := by
  refine ⟨P.exists_reassociation_of_obstruction₃_eq_zero q, ?_⟩
  rintro ⟨t,a,h⟩
  exact P.obstruction₃_eq_zero_iff.mpr
    ⟨t, (P.realizing_spec t).associative_iff.mpr h.coherentTranslations⟩

end CatLib.PicardMultiplication
