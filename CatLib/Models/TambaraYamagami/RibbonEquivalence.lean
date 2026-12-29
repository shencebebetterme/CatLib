/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:49:20 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Twists
public import CatLib.FusionCategory.Finiteness.BraidedClasses
public import CatLib.FusionCategory.Finiteness.PointedRank

/-! # Ribbon equivalences of Tambara–Yamagami categories

A braided equivalence preserves all twist components precisely when it
preserves the sign on the duality object. Thus each braided equivalence
class has two ribbon lifts, even after allowing arbitrary changes of labels. -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami
open CategoryTheory RibbonStructure
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {A B : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    [AddCommGroup B] [Fintype B] [DecidableEq B]
    {C D : Type*} [CategoryTheory.Category C] [FusionCategory ℂ C]
    [CategoryTheory.Category D] [FusionCategory ℂ D]

namespace NormalBasis
variable (P : NormalBasis A C) (Q : NormalBasis B D)

section Braided
variable [BraidedCategory C] [BraidedCategory D]
    (r : RibbonStructure C) (s : RibbonStructure D)

theorem map_ribbon_iff (E : LinearBraidedEquivalence ℂ C D) :
    (∀ X, E.equiv.functor.map (r.θ.hom.app X) = s.θ.hom.app (E.equiv.functor.obj X)) ↔
      P.ribbonEquiv r = Q.ribbonEquiv s := by
  obtain ⟨i,obj⟩ := P.map_braided Q E
  rw [P.basis.map_twist_iff P.generates Q.basis Q.generates E (labelEquiv i.equiv)
    (fun a => (obj a).some)]
  constructor
  · intro h
    apply Subtype.ext
    change P.basis.twist r.toBraidingTwist .duality * P.parameter.α =
      Q.basis.twist s.toBraidingTwist .duality * Q.parameter.α
    rw [h,labelEquiv_duality,i.map_root]
  · intro e a
    change P.sign _ = Q.sign _ at e
    rw [P.twists,Q.twists,e]
    cases a <;> simp [BraidingParameter.twistTable,i.map_pairing,i.map_root]

theorem ribbon_iff :
    EquivalentOver ℂ r s ↔
      Nonempty (BraidingIso P.parameter Q.parameter) ∧ P.ribbonEquiv r = Q.ribbonEquiv s := by
  rw [← P.braided_iff Q]
  exact ⟨fun ⟨E,h⟩ => ⟨⟨E⟩,(P.map_ribbon_iff Q r s E).mp h⟩,
    fun ⟨⟨E⟩,h⟩ => ⟨E,(P.map_ribbon_iff Q r s E).mpr h⟩⟩

end Braided

/-- The two ribbon choices do not depend on any identification of the
unit and the trivalent vertices beyond the chosen standard basis. -/
def ribbonChoicesEquiv : RibbonChoices C ≃ BraidingParameter P.χ P.τ × TwistSign :=
  (Equiv.sigmaCongrRight (fun _b : BraidedCategory C => P.ribbonEquiv)).trans
    ((Equiv.sigmaEquivProd _ _).trans (Equiv.prodCongr P.braidingEquiv (Equiv.refl _)))

end NormalBasis

section Arbitrary
variable (e : Label A ≃ SimpleClass C)
    (hm : ∀ a b c, fusionMultiplicity ℂ (e a).rep (e b).rep (e c).rep = fusion a b c)
include e hm

theorem card_ribbons [BraidedCategory C] : Nat.card (RibbonStructure C) = 2 :=
  (NormalBasis.of_labels e hm).choose.card_ribbons

theorem card_ribbonChoices :
    Nat.card (RibbonChoices C) = if ∀ a : A, a+a=0 then Fintype.card A * 4 else 0 := by
  let P := (NormalBasis.of_labels e hm).choose
  rw [Nat.card_congr P.ribbonChoicesEquiv,Nat.card_prod,card_twistSign,
    ← Nat.card_congr P.braidingEquiv,card_braidings e hm]
  split <;> simp [mul_assoc]

end Arbitrary
end CatLib.TambaraYamagami
