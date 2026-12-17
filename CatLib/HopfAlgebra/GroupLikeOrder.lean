/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:07:25 +08:00
-/
module

public import CatLib.HopfAlgebra.GroupLikeEmbedding
public import CatLib.HopfAlgebra.QuasiRep.NicholsZoellerField
public import Mathlib.GroupTheory.OrderOfElement

/-! # Orders of group-like elements (EGNO 6.2.7)

Apply Nichols–Zoeller to the canonical Hopf embedding of the group algebra.
Lagrange's theorem gives the corresponding assertion for subgroups and
individual elements. No algebraic closure assumption is required.
-/

@[expose] public section
namespace CatLib
open MonoidAlgebra

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The order of the group of group-like elements divides the dimension of H. -/
theorem card_groupLike_dvd_finrank : Nat.card (GroupLike k H) ∣ Module.finrank k H := by
  rw [← Module.finrank_eq_nat_card_basis (MonoidAlgebra.basis (GroupLike k H) k)]
  exact finrank_dvd_of_injective_bialgHom_of_field k liftGroupLikeBialgHom
    (liftGroupLikeBialgHom_injective k H)

/-- Every subgroup of the group of group-like elements satisfies the same divisibility. -/
theorem card_groupLike_subgroup_dvd_finrank (G : Subgroup (GroupLike k H)) :
    Nat.card G ∣ Module.finrank k H :=
  G.card_subgroup_dvd_card.trans (card_groupLike_dvd_finrank k H)

/-- The order of a group-like element divides the dimension of the Hopf algebra. -/
theorem orderOf_groupLike_dvd_finrank (g : GroupLike k H) : orderOf g ∣ Module.finrank k H :=
  (orderOf_dvd_natCard g).trans (card_groupLike_dvd_finrank k H)

/-- The same result for the order computed directly in the multiplicative monoid of H. -/
theorem orderOf_dvd_finrank_of_isGroupLikeElem {g : H} (hg : IsGroupLikeElem k g) :
    orderOf g ∣ Module.finrank k H := by
  let a : GroupLike k H := ⟨g, hg⟩
  change orderOf (GroupLike.valMonoidHom k H a) ∣ _
  rw [orderOf_injective _ GroupLike.val_injective]
  exact orderOf_groupLike_dvd_finrank k H a

end CatLib
