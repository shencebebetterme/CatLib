/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:29:21 +08:00
-/
module

public import CatLib.Classification.RankFive.Integral.Rules
public import CatLib.Models.RankFive.AffineGroups
public import CatLib.Models.RankFive.PermutationGroups
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-! # Finite groups realizing the seven integral rank-five fusion tables

Each group is specified concretely. The proof of its class number
is independent of any classification of finite groups.
-/

@[expose] public section
namespace CatLib.RankFive.IntegralRule

/-- A finite group giving the specified rank-five fusion ring.
For the Klein four Tambara–Yamagami rule we use the dihedral group
of order eight. -/
def group : IntegralRule → Type
  | .vecC5 => Multiplicative (ZMod 5)
  | .tyKlein => DihedralGroup 4
  | .repD14 => DihedralGroup 7
  | .repAffine20 => Affine20
  | .repFrobenius21 => Frobenius21
  | .repS4 => Equiv.Perm (Fin 4)
  | .repA5 => alternatingGroup (Fin 5)

instance groupInst : ∀ r : IntegralRule, Group r.group
  | .vecC5 => inferInstanceAs (Group (Multiplicative (ZMod 5)))
  | .tyKlein => inferInstanceAs (Group (DihedralGroup 4))
  | .repD14 => inferInstanceAs (Group (DihedralGroup 7))
  | .repAffine20 => inferInstanceAs (Group Affine20)
  | .repFrobenius21 => inferInstanceAs (Group Frobenius21)
  | .repS4 => inferInstanceAs (Group (Equiv.Perm (Fin 4)))
  | .repA5 => inferInstanceAs (Group (alternatingGroup (Fin 5)))

instance (r : IntegralRule) : Finite r.group := by cases r <;> simp only [group] <;> infer_instance

theorem card_group (r : IntegralRule) : Nat.card r.group = r.order := by
  cases r <;>
    simp only [order,group,Affine20,Frobenius21,SemidirectProduct.card,

      Nat.card_eq_fintype_card,Fintype.card_multiplicative,ZMod.card]
  all_goals decide

private theorem cyclic : Nat.card (ConjClasses (Multiplicative (ZMod 5))) = 5 := by
  apply classNumber_of_coordinates (Equiv.refl _) (fun _ => True)
  · exact fun x y => iff_true_intro (Commute.all x y) |>.symm
  · simp [Fintype.card_prod,ZMod.card]

private theorem square : Nat.card (ConjClasses (DihedralGroup 4)) = 5 := by
  refine classNumber_of_coordinates (Equiv.refl _) (fun z => z.1 * z.2 = z.2 * z.1)
    (fun _ _ => Iff.rfl) ?_
  decide +kernel

theorem classNumber (r : IntegralRule) : Nat.card (ConjClasses r.group) = 5 := by
  cases r
  · exact cyclic
  · exact square
  · exact DihedralGroup.card_conjClasses_odd (n := 7) ⟨3,rfl⟩
  · exact classNumber_affine20
  · exact classNumber_frobenius21
  · exact classNumber_symmetric_four
  · exact classNumber_alternating_five

end CatLib.RankFive.IntegralRule
