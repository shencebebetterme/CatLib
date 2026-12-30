/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:39:03 +08:00
-/
module

public import CatLib.GroupTheory.PreMetricInterval

/-! # Reduction in stages for pre-metric groups

For isotropic subgroups H ≤ K, reducing by H and then by K/H recovers
the reduction by K, including its quadratic form. We allow any realization
of the intermediate quotient by a surjective map preserving the form.
-/

@[expose] public section
noncomputable section
namespace CatLib.PreMetricForm.IsIsotropic
open AbelianThreeCocycle
set_option backward.isDefEq.respectTransparency false

variable {k G D : Type*} [Field k] [CommGroup G] [Finite G] [CommGroup D] [Finite D]
    {Q : PreMetricForm k G} {W : PreMetricForm k D} {H K : Subgroup G} {U : Subgroup D}
    (b : Q.IsIsotropic K) (le : H ≤ K) (u : W.IsIsotropic U) (f : Q.perp H →* D)
    (surj : Function.Surjective f) (q : ∀ x, W.q (f x) = Q.q x.val)
    (mem : ∀ x, f x ∈ U ↔ x.val ∈ K)

include b le surj q mem in
/-- The orthogonal complement at the second stage is the image of the
original orthogonal complement of the larger subgroup. -/
theorem mem_perp_via (x : Q.perp H) : f x ∈ W.perp U ↔ x.val ∈ Q.perp K := by
  have p (y : Q.perp H) :
      polarization W.q (f x) (f y) = polarization Q.q x.val y.val := by
    rw [polarization, ← map_mul, q, q, q]
    rfl
  rw [W.mem_perp,Q.mem_perp]
  constructor
  · intro h y hy
    let z : Q.perp H := ⟨y,b.le_perp_of_le le hy⟩
    exact (p z).symm.trans (h _ ((mem z).mpr hy))
  · intro h y hy
    obtain ⟨z,rfl⟩ := surj y
    exact (p z).trans (h _ ((mem z).mp hy))

include surj q mem in
/-- A prescribed intermediate form gives an isometry of the reductions.
The coset formula fixes the isometry even if the intermediate quotient
has several automorphisms. -/
theorem reduction_via :
    ∃ e : Q.Reduction K ≃* W.Reduction U, (∀ z, u.reduction.q (e z) = b.reduction.q z) ∧
      ∀ x : Q.perp K, ∃ y : W.perp U,
        y.val = f ⟨x.val,Q.perp_antitone le x.property⟩ ∧
        e (QuotientGroup.mk x) = QuotientGroup.mk y := by
  let i := Subgroup.inclusion (Q.perp_antitone le)
  let g : Q.perp K →* W.perp U := (f.comp i).codRestrict (W.perp U)
    (fun x => (b.mem_perp_via le f surj q mem (i x)).mpr x.property)
  have onto : Function.Surjective g := by
    intro y
    obtain ⟨x,hx⟩ := surj y.val
    have hx' : f x ∈ W.perp U := hx.symm ▸ y.property
    exact ⟨⟨x.val,(b.mem_perp_via le f surj q mem x).mp hx'⟩,Subtype.ext hx⟩
  let F := (W.projection U).comp g
  have ker : F.ker = K.subgroupOf (Q.perp K) := by
    ext x
    change QuotientGroup.mk (g x) = (1 : W.Reduction U) ↔ x.val ∈ K
    rw [QuotientGroup.eq_one_iff]
    exact mem (i x)
  have full : Function.Surjective F := (QuotientGroup.mk'_surjective _).comp onto
  let e := (QuotientGroup.quotientMulEquivOfEq ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective F full)
  refine ⟨e,fun z => ?_,fun x => ⟨g x,rfl,rfl⟩⟩
  exact QuotientGroup.induction_on z fun x => q (i x)

/-- A surjection preserving the form induces an isometry after reduction by
an isotropic subgroup and its full inverse image. In particular this applies
to change of coordinates on the ambient group. -/
theorem reduction_of_surjective (g : G →* D) (onto : Function.Surjective g)
    (form : ∀ x, W.q (g x) = Q.q x) (support : ∀ x, g x ∈ U ↔ x ∈ K) :
    ∃ e : Q.Reduction K ≃* W.Reduction U, (∀ z, u.reduction.q (e z) = b.reduction.q z) ∧
      ∀ x : Q.perp K, ∃ y : W.perp U, y.val = g x.val ∧
        e (QuotientGroup.mk x) = QuotientGroup.mk y := by
  let p := g.comp (Q.perp ⊥).subtype
  have full : Function.Surjective p := by
    intro y
    obtain ⟨x,rfl⟩ := onto y
    exact ⟨⟨x,Q.perp_antitone bot_le (Q.le_perp_perp ⊤ (Subgroup.mem_top x))⟩,rfl⟩
  exact b.reduction_via (bot_le : ⊥ ≤ K) u p full (fun x => form x.val) (fun x => support x.val)

/-- Specialization to the canonical orthogonal quotient. -/
theorem reduction_trans (a : Q.IsIsotropic H) (J : Set.Ici (⟨H,a⟩ : Q.IsotropicSubgroups)) :
    Nonempty (J.val.property.reduction.asQuadraticMap.IsometryEquiv
      (a.pushforward J).property.reduction.asQuadraticMap) := by
  rw [PreMetricForm.isometry_iff]
  obtain ⟨e,h,_⟩ := J.val.property.reduction_via J.property (a.pushforward J).property
    (Q.projection H) (QuotientGroup.mk'_surjective _) a.reduction_mk (a.mem_pushforward J)
  exact ⟨e,h⟩

end CatLib.PreMetricForm.IsIsotropic
