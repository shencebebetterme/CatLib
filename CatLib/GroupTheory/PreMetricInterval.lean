/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:47:00 +08:00
-/
module

public import CatLib.GroupTheory.PreMetricReduction
public import CatLib.Algebra.QuadraticForm.MetricGroup

/-! # Isotropy and successive reduction

Isotropic subgroups of a reduction correspond to isotropic subgroups of
the original group containing the one used in the reduction. This identifies
maximality with anisotropy of the reduced quadratic map.
-/

@[expose] public section
noncomputable section
namespace CatLib.PreMetricForm
variable {k G D : Type*} [Field k] [CommGroup G] [Finite G] [CommGroup D] [Finite D]
    (Q : PreMetricForm k G) (W : PreMetricForm k D)

/-- Isometry acts on the ordered sets of isotropic subgroups by direct image. -/
def isotropicCongr (e : G ≃* D) (he : ∀ x, W.q (e x) = Q.q x) :
    Q.IsotropicSubgroups ≃o W.IsotropicSubgroups where
  toFun H := ⟨H.val.map e.toMonoidHom, by
    rintro _ ⟨x,hx,rfl⟩
    exact (he x).trans (H.property x hx)⟩
  invFun K := ⟨K.val.comap e.toMonoidHom, fun x hx =>
    (he x).symm.trans (K.property _ hx)⟩
  left_inv _ := Subtype.ext (Subgroup.comap_map_eq_self_of_injective e.injective _)
  right_inv _ := Subtype.ext (Subgroup.map_comap_eq_self_of_surjective e.surjective _)
  map_rel_iff' := by
    intro H K
    change H.val.map e.toMonoidHom ≤ K.val.map e.toMonoidHom ↔ H.val ≤ K.val
    rw [Subgroup.map_le_iff_le_comap, Subgroup.comap_map_eq_self_of_injective e.injective]

theorem anisotropic_iff : Q.asQuadraticMap.Anisotropic ↔ ∀ x, Q.q x = 1 → x = 1 := Iff.rfl

theorem anisotropic_iff_subsingleton :
    Q.asQuadraticMap.Anisotropic ↔ Subsingleton Q.IsotropicSubgroups := by
  rw [Q.anisotropic_iff]
  constructor
  · intro h
    have eq (K : Q.IsotropicSubgroups) : K.val = ⊥ :=
      eq_bot_iff.mpr fun x hx => Subgroup.mem_bot.mpr (h x (K.property x hx))
    exact ⟨fun K L => Subtype.ext ((eq K).trans (eq L).symm)⟩
  · intro hs x hx
    let K : Q.IsotropicSubgroups := ⟨Subgroup.zpowers x,Q.isIsotropic_zpowers_iff.mpr hx⟩
    have e : K.val = ⊥ := congrArg Subtype.val (hs.elim K ⟨⊥,Q.isIsotropic_bot⟩)
    exact Subgroup.mem_bot.mp (show x ∈ (⊥ : Subgroup G) from e ▸
      (show x ∈ K.val from Subgroup.mem_zpowers _))

variable {Q} {H : Subgroup G} (h : Q.IsIsotropic H)

theorem IsIsotropic.le_perp_of_le {K : Subgroup G} (iso : Q.IsIsotropic K) (le : H ≤ K) :
    K ≤ Q.perp H := iso.le_perp.trans (Q.perp_antitone le)

/-- The projection from the orthogonal complement to the group of the reduction. -/
abbrev projection (Q : PreMetricForm k G) (H : Subgroup G) :
    Q.perp H →* Q.Reduction H := QuotientGroup.mk' _

namespace IsIsotropic
local notation "I" => Set.Ici (Subtype.mk H h : IsotropicSubgroups Q)

/-- The subgroup above an isotropic subgroup in the quotient. -/
def pullback (K : h.reduction.IsotropicSubgroups) : I := by
  let T := K.val.comap (Q.projection H)
  refine ⟨⟨T.map (Q.perp H).subtype,?_⟩,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact K.property _ hx
  · intro x hx
    let a : Q.perp H := ⟨x,h.le_perp hx⟩
    refine ⟨a,?_,rfl⟩
    change QuotientGroup.mk a ∈ K.val
    rw [(QuotientGroup.eq_one_iff a).mpr hx]
    exact K.val.one_mem

/-- The subgroup in the quotient obtained by reducing a larger isotropic
subgroup. -/
def pushforward (K : I) : h.reduction.IsotropicSubgroups := by
  refine ⟨(K.val.val.subgroupOf (Q.perp H)).map (Q.projection H),?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact K.val.property _ hx

private theorem ker_le_subgroup (K : I) : (Q.projection H).ker ≤ K.val.val.subgroupOf (Q.perp H) := by
  rw [projection,QuotientGroup.ker_mk']
  exact Subgroup.subgroupOf_mono _ K.property

theorem pullback_pushforward (K : I) : h.pullback (h.pushforward K) = K := by
  apply Subtype.ext
  apply Subtype.ext
  change (((K.val.val.subgroupOf (Q.perp H)).map (Q.projection H)).comap
    (Q.projection H)).map (Q.perp H).subtype = K.val.val
  rw [Subgroup.comap_map_eq_self (h.ker_le_subgroup K),
    Subgroup.map_subgroupOf_eq_of_le (K.val.property.le_perp_of_le K.property)]

theorem pushforward_pullback (K : h.reduction.IsotropicSubgroups) :
    h.pushforward (h.pullback K) = K := by
  apply Subtype.ext
  change (((K.val.comap (Q.projection H)).map (Q.perp H).subtype).comap
    (Q.perp H).subtype).map (Q.projection H) = K.val
  rw [Subgroup.comap_map_eq_self_of_injective (Q.perp H).subtype_injective]
  exact Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) _

@[simp] theorem mem_pushforward (K : I) (x : Q.perp H) :
    QuotientGroup.mk x ∈ (h.pushforward K).val ↔ x.val ∈ K.val.val := by
  change x ∈ ((K.val.val.subgroupOf (Q.perp H)).map (Q.projection H)).comap (Q.projection H) ↔ _
  rw [Subgroup.comap_map_eq_self (h.ker_le_subgroup K), Subgroup.mem_subgroupOf]

/-- The correspondence theorem for isotropic subgroups at each stage of
condensation. -/
def intervalOrderIso : I ≃o h.reduction.IsotropicSubgroups where
  toFun := h.pushforward
  invFun := h.pullback
  left_inv := h.pullback_pushforward
  right_inv := h.pushforward_pullback
  map_rel_iff' := by
    intro K L
    constructor
    · intro le
      have t : h.pullback (h.pushforward K) ≤ h.pullback (h.pushforward L) :=
        Subgroup.map_mono (Subgroup.comap_mono le)
      simpa only [pullback_pushforward] using t
    · exact fun le => Subgroup.map_mono (Subgroup.subgroupOf_mono _ le)

/-- An isotropic subgroup is maximal precisely when its reduction has
anisotropic quadratic form. -/
theorem isMax_iff_anisotropic :
    IsMax (⟨H,h⟩ : Q.IsotropicSubgroups) ↔ h.reduction.asQuadraticMap.Anisotropic := by
  rw [anisotropic_iff_subsingleton]
  constructor
  · intro mx
    have : Subsingleton I := ⟨fun a b => Subtype.ext
      (le_antisymm ((mx a.property).trans b.property) ((mx b.property).trans a.property))⟩
    exact h.intervalOrderIso.surjective.subsingleton
  · intro hs K le
    have t : (⟨K,le⟩ : I) = ⟨⟨H,h⟩,Set.self_mem_Ici⟩ :=
      h.intervalOrderIso.injective (hs.elim _ _)
    exact (congrArg Subtype.val t).le

end IsIsotropic
end CatLib.PreMetricForm
