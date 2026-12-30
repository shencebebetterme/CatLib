/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:47:23 +08:00
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Successive quotients described by an inverse image

The intermediate subgroup is often specified downstairs. The third
isomorphism theorem then compares two quotient maps on the nose.
The cardinality formula uses no finiteness assumptions.
-/

@[expose] public section
noncomputable section

theorem Subgroup.card_comap_of_surjective {G D : Type*} [Group G] [Group D]
    (B : Subgroup D) {f : G →* D} (hf : Function.Surjective f) :
    Nat.card (B.comap f) = Nat.card f.ker * Nat.card B := by
  have c := Subgroup.card_mul_index (f.ker.subgroupOf (B.comap f))
  have e := Nat.card_congr (Subgroup.subgroupOfEquivOfLe (Subgroup.ker_le_comap f B)).toEquiv
  have i : (f.ker.subgroupOf (B.comap f)).index = Nat.card B :=
    (Subgroup.relIndex_ker _ f).trans
      (congrArg (fun H : Subgroup D => Nat.card H) (Subgroup.map_comap_eq_self_of_surjective hf B))
  rw [e,i] at c
  exact c.symm

namespace QuotientGroup
variable {G : Type*} [Group G] (H K : Subgroup G) [H.Normal] (B : Subgroup (G ⧸ H))
    (e : K = B.comap (mk' H))

include e in
theorem tower_image : K.map (mk' H) = B := by
  rw [e,Subgroup.map_comap_eq_self_of_surjective (mk'_surjective _)]

variable [K.Normal]

include e in
theorem tower_normal : B.Normal := by
  rw [← tower_image H K B e]
  exact Subgroup.Normal.map inferInstance _ (mk'_surjective _)

variable [B.Normal]

def quotientTowerEquiv (e : K = B.comap (mk' H)) : (G ⧸ H) ⧸ B ≃* G ⧸ K :=
  (quotientMulEquivOfEq (tower_image H K B e).symm).trans
    (quotientQuotientEquivQuotient H K (by
      rw [e]
      exact (ker_mk' H).symm.le.trans (Subgroup.ker_le_comap _ _)))

theorem quotientTowerEquiv_mk (g : G) :
    quotientTowerEquiv H K B e (mk' B (mk' H g)) = mk' K g := by
  unfold quotientTowerEquiv
  rw [MulEquiv.trans_apply]
  change quotientQuotientEquivQuotient _ _ _
    (quotientMulEquivOfEq _ ((g : G ⧸ H) : (G ⧸ H) ⧸ B)) = _
  rw [quotientMulEquivOfEq_mk,quotientQuotientEquivQuotient_apply_mk]
  rfl

end QuotientGroup
