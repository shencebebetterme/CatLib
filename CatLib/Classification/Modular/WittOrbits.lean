/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:48:48 +08:00
-/
module

public import CatLib.Classification.Modular.WittInvolutions

/-! # Witt equivalence up to orientation

The seventy oriented classes give four fixed points and thirty-three
pairs. The classification identifies the quotient of actual modular
categories by equality up to sign with these thirty-seven orbits.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory LowRankModular
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace LowRankModular.WittLabel

/-- The two signs act by keeping or reversing the braiding. -/
abbrev signAction : MulAction ℤˣ WittLabel where
  smul g x := if g = 1 then x else x.reverse
  one_smul x := rfl
  mul_smul g h x := by
    rcases Int.units_eq_one_or g with rfl|rfl <;>
      rcases Int.units_eq_one_or h with rfl|rfl <;>
        first | rfl | exact (reverse_reverse x).symm

attribute [local instance] signAction

abbrev Orbit := Quotient (MulAction.orbitRel ℤˣ WittLabel)
def orbit (x : WittLabel) : Orbit := Quotient.mk _ x

theorem orbit_eq_iff (x y : WittLabel) :
    x.orbit = y.orbit ↔ x.value = y.value ∨ x.value = -y.value := by
  rw [orbit,orbit,Quotient.eq,MulAction.orbitRel_apply,MulAction.mem_orbit_iff,
    ← reverse_value,value_injective.eq_iff,value_injective.eq_iff]
  constructor
  · rintro ⟨g,rfl⟩
    rcases Int.units_eq_one_or g with rfl|rfl
    · exact .inl rfl
    exact .inr rfl
  rintro (rfl|rfl)
  · exact ⟨1,rfl⟩
  exact ⟨-1,rfl⟩

/-- Burnside's formula for the action of the two signs. -/
theorem card_orbits : Nat.card Orbit = 37 := by
  classical
  have : Finite WittLabel := (Nat.card_pos_iff.mp (show 0 < Nat.card WittLabel by
    rw [card]; decide)).2
  let := Fintype.ofFinite Orbit
  let (g : ℤˣ) := Fintype.ofFinite (MulAction.fixedBy WittLabel g)
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group ℤˣ WittLabel
  have t : Nat.card (MulAction.fixedBy WittLabel (1:ℤˣ)) = 70 := by
    rw [MulAction.fixedBy_one_eq_univ,Nat.card_congr (Equiv.Set.univ _),card]
  have u : Nat.card (MulAction.fixedBy WittLabel (-1:ℤˣ)) = 4 := card_fixed
  rw [show (Finset.univ : Finset ℤˣ) = {1,-1} by decide,
    Finset.sum_pair (by decide : (1:ℤˣ) ≠ -1),Fintype.card_units_int,
    ← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,t,u] at h
  change 70 + 4 = Nat.card Orbit * 2 at h
  omega

end LowRankModular.WittLabel

namespace RibbonStructure.IsModular
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    {r : RibbonStructure C} (m : r.IsModular ℂ) (hi : Nat.card (SimpleClass C) ≤ 5)
    {D : Type*} [Category* D] [FusionCategory ℂ D] [BraidedCategory D]
    {s : RibbonStructure D} (n : s.IsModular ℂ) (hd : Nat.card (SimpleClass D) ≤ 5)

theorem wittLabel_eq_reverse_iff :
    m.wittLabel hi = (n.wittLabel hd).reverse ↔ m.wittClass = -n.wittClass := by
  rw [← WittLabel.value_injective.eq_iff,WittLabel.reverse_value,wittLabel_value,wittLabel_value]

theorem wittLabel_orbit_eq_iff :
    (m.wittLabel hi).orbit = (n.wittLabel hd).orbit ↔
      m.wittClass = n.wittClass ∨ m.wittClass = -n.wittClass := by
  rw [WittLabel.orbit_eq_iff,wittLabel_value,wittLabel_value]

end RibbonStructure.IsModular

namespace LowRankModular.WittModels
variable {l : ℕ}

/-- Compare the two unordered pairs with repetitions, in the Witt group. -/
def unorientedSetoid (l : ℕ) : Setoid (WittModels l) :=
  Setoid.ker (fun X => s(X.witt,-X.witt))

theorem unoriented_iff (X Y : WittModels l) :
    (unorientedSetoid l).r X Y ↔ X.witt = Y.witt ∨ X.witt = -Y.witt := by
  rw [unorientedSetoid,Setoid.ker_def,Sym2.eq_iff]
  simp only [neg_eq_iff_eq_neg,neg_neg,and_self]

theorem unoriented_classification (lo : l ≤ 2) :
    ClassifiedBy (unorientedSetoid l) (fun X => X.index.orbit) (fun _ => True) where
  exists_iff x := by
    obtain ⟨i,rfl⟩ := Quotient.exists_rep x
    obtain ⟨X,h⟩ := ((classification lo).exists_iff i).mp trivial
    exact iff_of_true trivial ⟨X,congrArg WittLabel.orbit h⟩
  equiv_iff X Y := by rw [unoriented_iff,WittLabel.orbit_eq_iff,value_index,value_index]

theorem card_unoriented (lo : l ≤ 2) : Nat.card (Quotient (unorientedSetoid l)) = 37 :=
  (Nat.card_congr (unoriented_classification lo).labelsEquiv).trans WittLabel.card_orbits

end LowRankModular.WittModels
end CatLib
