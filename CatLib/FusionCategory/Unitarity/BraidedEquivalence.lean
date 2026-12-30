/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:17:50 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.BraidedClasses
public import CatLib.FusionCategory.Unitarity.Reutter
public import CatLib.FusionCategory.Dimension.PositiveRibbon
public import CatLib.TensorCategory.Functor.Equivalence.Laws

/-! # Braided and ribbon equivalence in the unitary setting

Reutter's replacement makes an abstract braided equivalence unitary.
On positive ribbon categories this replacement also preserves the twist.
-/

@[expose] public section
namespace CatLib
open CategoryTheory TensorCategory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

theorem TensorCategory.isBraidedEquivalent_iff_unitary {C D : Type*} [Category* C]
    [Category* D] [UFC C] [UFC D] [BraidedCategory C] [BraidedCategory D] :
    IsBraidedEquivalent ℂ C D ↔
      ∃ (F : C ⥤ D) (_ : F.Braided), IsUnitaryMonoidalEquivalence F := by
  constructor
  · intro t
    obtain ⟨e,m,a,l⟩ := (isBraidedEquivalent_iff ℂ _ _).mp t
    obtain ⟨G,k,i,q,b,g,_,p,s⟩ := Unitary.replace_braided e.functor
    exact ⟨G,k,b,g,q,p,s⟩
  · rintro ⟨F,m,a,l,q,_⟩
    exact ⟨F,m,IsFaithfulExactLinear.of_isEquivalence F,q⟩

namespace RibbonStructure

variable {C D : Type*} [Category* C] [Category* D]

theorem equivalentOver_iff_braided_of_positive
    [BraidedFusionCategory ℂ C] [BraidedFusionCategory ℂ D]
    {r : RibbonStructure C} {s : RibbonStructure D} (p : PositiveRibbon r) (q : PositiveRibbon s) :
    EquivalentOver ℂ r s ↔ Nonempty (LinearBraidedEquivalence ℂ C D) :=
  ⟨fun ⟨E,_⟩ => ⟨E⟩,fun ⟨E⟩ => ⟨E,p.map_app q _ E.equiv.fullyFaithfulFunctor⟩⟩

theorem equivalentOver_iff_unitary
    [UnitaryBraidedFusionCategory C] [UnitaryBraidedFusionCategory D]
    {r : RibbonStructure C} {s : RibbonStructure D} (p : PositiveRibbon r) (q : PositiveRibbon s) :
    EquivalentOver ℂ r s ↔ ∃ (F : C ⥤ D) (_ : F.Braided),
      IsUnitaryMonoidalEquivalence F ∧ PreservesTwist F r.θ s.θ := by
  rw [equivalentOver_iff_braided_of_positive p q,← isBraidedEquivalent_iff_nonempty,
    isBraidedEquivalent_iff_unitary]
  constructor
  · rintro ⟨F,b,a,l,e,u,t⟩
    exact ⟨F,b,⟨a,l,e,u,t⟩,p.map_app q F F.asEquivalence.fullyFaithfulFunctor⟩
  · exact fun ⟨F,b,w,_⟩ => ⟨F,b,w⟩

end RibbonStructure
end CatLib
