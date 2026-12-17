/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:48:02 +08:00
-/
module

public import CatLib.TwoCategory.Local.Ordered.Subgroup
public import CatLib.TwoCategory.Local.Ordered.Successive

/-! # Local modules over a subgroup and their duals

In the powerset of an abelian group the braided 2-category obtained
by condensation along a subgroup `H` is the ordered powerset of
the quotient `G ⧸ H`. An object has a dual precisely when its carrier
is one coset of `H`. This supplies nontrivial examples with nonidentity
1-cells and with both dualizable and nondualizable objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray.Ordered.Alg
open CategoryTheory
open scoped Pointwise
set_option backward.isDefEq.respectTransparency false
attribute [local instance] orderedThin
variable {G : Type*} [CommGroup G] (H : Subgroup G)

/-- Symmetric braiding of the pointwise powerset. -/
def powersetBraiding (G : Type*) [CommGroup G] : Braiding (gray (Set G)) :=
  braidingOfComm mul_comm

/-- The ordered local modules for `H`. -/
abbrev SubgroupLocal := (subgroup H).Local (powersetBraiding G)

/-- Condensation takes a saturated set to the set of its cosets. -/
def localCosets : SubgroupLocal H ≃o Set (G ⧸ H) :=
  (Local.fixedPoints _ _).trans (cosets H)

theorem localCosets_apply (m : SubgroupLocal H) :
    localCosets H m = (QuotientGroup.mk' H) '' m.obj := rfl

@[simp] theorem localCosets_one : localCosets H 1 = 1 := cosets_unit H

@[simp] theorem localCosets_mul (m n : SubgroupLocal H) :
    localCosets H (m * n) = localCosets H m * localCosets H n :=
  Set.image_mul (QuotientGroup.mk' H)

/-- The coset comparison is a strict braided biequivalence, including
both hexagon modifications. -/
def quotientBraided :
    StrictBraidedEquivalence (Local.braiding (subgroup H) (powersetBraiding G))
      (powersetBraiding (G ⧸ H)) :=
  Thin.bundle (liftEquivalence (localCosets H))
    (lift_strictBraided _ (localCosets_one H) (localCosets_mul H) _ _)

/-- Free induction followed by condensation is direct image along
the quotient homomorphism. -/
theorem quotient_free (X : Set G) :
    localCosets H (Local.free (subgroup H) (powersetBraiding G) X) =
      (QuotientGroup.mk' H) '' X := by
  change (QuotientGroup.mk' H) '' (X * (H : Set G)) = _
  rw [Set.image_mul, cosets_unit, mul_one]

/-- A local module admits a dual precisely when its set of quotient
labels is a singleton. -/
theorem dual_iff_singleton (m : SubgroupLocal H) :
    (∃ n : SubgroupLocal H, Nonempty ((gray (SubgroupLocal H)).DualPair ⟨m⟩ ⟨n⟩)) ↔
      ∃ c : G ⧸ H, localCosets H m = {c} := by
  constructor
  · rintro ⟨n,h⟩
    have e : m * n = 1 := Local.ext ((Local.dual_iff m n).mp h)
    have p : localCosets H m * localCosets H n = 1 := by
      rw [← localCosets_mul, e, localCosets_one]
    obtain ⟨c,_,hc,_,_⟩ := Set.mul_eq_one_iff.mp p
    exact ⟨c,hc⟩
  · rintro ⟨c,hc⟩
    let n := (localCosets H).symm {c⁻¹}
    have e : m * n = 1 := by
      apply (localCosets H).injective
      rw [localCosets_mul, hc, localCosets_one, show localCosets H n = {c⁻¹} from
        (localCosets H).apply_symm_apply _, Set.singleton_mul_singleton, mul_inv_cancel]
      rfl
    exact ⟨n, (Local.dual_iff m n).mpr (congrArg Local.obj e)⟩

/-- Equivalently, the dualizable modules are exactly the translates
of the regular algebra. -/
theorem dual_iff_coset (m : SubgroupLocal H) :
    (∃ n : SubgroupLocal H, Nonempty ((gray (SubgroupLocal H)).DualPair ⟨m⟩ ⟨n⟩)) ↔
      ∃ g : G, m.obj = {g} * (H : Set G) := by
  rw [dual_iff_singleton]
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective H c
    have e : m = Local.free (subgroup H) (powersetBraiding G) {g} := by
      apply (localCosets H).injective
      rw [hc, quotient_free, Set.image_singleton]
    exact ⟨g, congrArg Local.obj e⟩
  · rintro ⟨g,hg⟩
    refine ⟨QuotientGroup.mk' H g, ?_⟩
    rw [localCosets_apply, hg, Set.image_mul, cosets_unit, mul_one, Set.image_singleton]

/-- A strict inclusion of local objects exists for every subgroup,
even for the full subgroup. -/
theorem proper_arrow : ∃ m : SubgroupLocal H, m < 1 := by
  refine ⟨(localCosets H).symm ∅, (localCosets H).lt_iff_lt.mp ?_⟩
  rw [OrderIso.apply_symm_apply, localCosets_one]
  exact Set.empty_ssubset.mpr Set.one_nonempty

/-- The empty module obstructs global rigidity of this example. -/
theorem not_all_duals : ¬ (gray (SubgroupLocal H)).HasDuals := by
  intro h
  obtain ⟨y,k⟩ := h.right ⟨(localCosets H).symm ∅⟩
  obtain ⟨c,hc⟩ := (dual_iff_singleton H _).mp ⟨y.as,k⟩
  rw [OrderIso.apply_symm_apply] at hc
  exact Set.singleton_ne_empty c hc.symm

/-- A chain of subgroups exhibits successive condensation as an
equivalence of braided Gray monoids in this family. -/
def successiveSubgroups {H L : Subgroup G} (i : H ≤ L) :
    StrictBraidedEquivalence
      (Local.braiding (internal (powersetBraiding G) (inclusion i))
        (Local.braiding (subgroup H) (powersetBraiding G)))
      (Local.braiding (subgroup L) (powersetBraiding G)) :=
  successiveBraided _ _

end CatLib.TwoCategory.Gray.Ordered.Alg
