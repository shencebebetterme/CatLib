/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:21:29 +08:00
-/
module

public import CatLib.GroupTheory.AbelianTraceCyclic
public import CatLib.GroupTheory.CharacterCount
public import CatLib.GroupTheory.CharacterIndex
public import CatLib.GroupTheory.PreMetricRadical
public import CatLib.GroupTheory.PreMetricComplement
public import CatLib.GroupTheory.PreMetricGroup

/-! # Isotropic reduction of a finite pre-metric group

For an isotropic subgroup `H`, the quadratic function descends from the
orthogonal complement to `Hᗮ / H`. Over every field the reduction is
metric exactly when the original radical is contained in `H`.
-/

@[expose] public section
noncomputable section
namespace CatLib.PreMetricForm
open AbelianThreeCocycle

variable {k G : Type*} [Field k] [CommGroup G] [Finite G] (Q : PreMetricForm k G)

/-- A subgroup is isotropic when every one of its elements has trivial
quadratic value. -/
def IsIsotropic (H : Subgroup G) : Prop := ∀ x ∈ H, Q.q x = 1

/-- The poset of isotropic subgroups, ordered by inclusion. -/
abbrev IsotropicSubgroups := {H : Subgroup G // Q.IsIsotropic H}

theorem isIsotropic_bot : Q.IsIsotropic ⊥ := by
  intro x hx
  rw [Subgroup.mem_bot.mp hx]
  exact quadratic_one Q.toQuadraticForm

@[simp] theorem isIsotropic_zpowers_iff {x : G} :
    Q.IsIsotropic (Subgroup.zpowers x) ↔ Q.q x = 1 := by
  refine ⟨fun h => h _ (Subgroup.mem_zpowers _), ?_⟩
  intro hx y hy
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  exact (quadratic_zpow Q.toQuadraticForm x n).trans (by simp [toQuadraticForm, hx])

/-- The subgroup annihilating `H` under the polarization. -/
def perp (H : Subgroup G) : Subgroup G :=
  ((MonoidHom.domRestrictHom H kˣ).comp (bilinear Q.toQuadraticForm)).ker

theorem mem_perp {H : Subgroup G} {x : G} :
    x ∈ Q.perp H ↔ ∀ y ∈ H, polarization Q.q x y = 1 :=
  MonoidHom.domRestrict_eq_one_iff

theorem perp_antitone : Antitone Q.perp :=
  fun _ _ h _ hx => Q.mem_perp.mpr fun y hy => Q.mem_perp.mp hx y (h hy)

theorem le_perp_perp (H : Subgroup G) : H ≤ Q.perp (Q.perp H) := by
  intro x hx
  apply Q.mem_perp.mpr
  intro y hy
  exact (Units.ext (Q.pointedS_comm x y)).trans (Q.mem_perp.mp hy x hx)

variable {Q} {H : Subgroup G}

theorem IsIsotropic.mono {K : Subgroup G} (h : Q.IsIsotropic K) (le : H ≤ K) :
    Q.IsIsotropic H := fun x hx => h x (le hx)

theorem IsIsotropic.le_perp (h : Q.IsIsotropic H) : H ≤ Q.perp H := by
  intro x hx
  apply Q.mem_perp.mpr
  intro y hy
  simp only [polarization, h _ (H.mul_mem hx hy), h _ hx, h _ hy, mul_one, div_one]

/-- The group of the reduction. The subgroup in the denominator is the
intersection with the orthogonal complement, equal to `H` under isotropy. -/
abbrev Reduction (Q : PreMetricForm k G) (H : Subgroup G) :=
  Q.perp H ⧸ H.subgroupOf (Q.perp H)

theorem IsIsotropic.constant_on_cosets (h : Q.IsIsotropic H) (x y : Q.perp H)
    (e : QuotientGroup.leftRel (H.subgroupOf (Q.perp H)) x y) :
    Q.q x.val = Q.q y.val := by
  have hy : x.val⁻¹ * y.val ∈ H := (QuotientGroup.leftRel_apply (x := x) (y := y)).mp e
  have eq := div_eq_one.mp (Q.mem_perp.mp x.property _ hy)
  rw [mul_inv_cancel_left, h _ hy, mul_one] at eq
  exact eq.symm

/-- The quotient form, computed on any representative in the orthogonal
complement. -/
def IsIsotropic.reduction (h : Q.IsIsotropic H) : PreMetricForm k (Q.Reduction H) where
  q := Quotient.lift (fun x : Q.perp H => Q.q x.val) h.constant_on_cosets
  inv x := QuotientGroup.induction_on x fun a => Q.inv a.val
  polar_mul x y z := QuotientGroup.induction_on x fun a =>
    QuotientGroup.induction_on y fun b =>
      QuotientGroup.induction_on z fun c => Q.polar_mul a.val b.val c.val

@[simp] theorem IsIsotropic.reduction_mk (h : Q.IsIsotropic H) (x : Q.perp H) :
    h.reduction.q (QuotientGroup.mk x) = Q.q x.val := rfl

theorem IsIsotropic.card_reduction_mul (h : Q.IsIsotropic H) :
    Nat.card (Q.Reduction H) * Nat.card H = Nat.card (Q.perp H) := by
  rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe h.le_perp).toEquiv]
  exact (H.subgroupOf (Q.perp H)).card_eq_card_quotient_mul_card_subgroup.symm

/-- Orthogonality is controlled by the restriction of the polarization
to the subgroup, including any intersection with the radical. -/
theorem index_perp (Q : PreMetricForm k G) (H : Subgroup G) :
    (Q.perp H).index = Q.radical.relIndex H := by
  let b := (MonoidHom.domRestrictHom H kˣ).comp (bilinear Q.toQuadraticForm)
  have e : b.flip.ker = Q.radical.subgroupOf H := by
    ext x
    change b.flip x = 1 ↔ x.val ∈ Q.radical
    rw [Q.mem_radical]
    exact ⟨fun h y => (Units.ext (Q.pointedS_comm x y)).trans (DFunLike.congr_fun h y),
      fun h => MonoidHom.ext fun y => (Units.ext (Q.pointedS_comm y x)).trans (h y)⟩
  exact (bicharacter_kernel_index b).trans (congrArg Subgroup.index e)

theorem radical_le_perp (Q : PreMetricForm k G) (H : Subgroup G) :
    Q.radical ≤ Q.perp H :=
  fun x h => Q.mem_perp.mpr fun y _ => (Q.mem_radical x).mp h y

theorem index_perp_mul_index_sup (Q : PreMetricForm k G) (H : Subgroup G) :
    (Q.perp H).index * (H ⊔ Q.radical).index = Q.radical.index := by
  rw [Q.index_perp,← Subgroup.relIndex_sup_right (K := Q.radical) (H := H),
    Subgroup.relIndex_mul_index le_sup_right]

/-- Double orthogonality recovers the subgroup together with the radical. -/
theorem perp_perp_eq_sup (Q : PreMetricForm k G) (H : Subgroup G) :
    Q.perp (Q.perp H) = H ⊔ Q.radical := by
  have e := Q.index_perp_mul_index_sup (Q.perp H)
  rw [sup_eq_left.mpr (Q.radical_le_perp H), mul_comm] at e
  have d := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero
    (Subgroup.index_ne_zero_of_finite (H := Q.perp H))) ((Q.index_perp_mul_index_sup H).trans e.symm)
  exact (Subgroup.eq_of_index_dvd_index
    (sup_le (Q.le_perp_perp H) (Q.radical_le_perp _)) (dvd_of_eq d)).symm

theorem IsMetric.card_perp_mul (nd : Q.IsMetric) (H : Subgroup G) :
    Nat.card (Q.perp H) * Nat.card H = Nat.card G := by
  have e := Q.index_perp H
  rw [Q.isMetric_iff_radical_eq_bot.mp nd,Subgroup.relIndex_bot_left] at e
  rw [← e,Subgroup.card_mul_index]

theorem IsMetric.perp_perp (nd : Q.IsMetric) (H : Subgroup G) :
    Q.perp (Q.perp H) = H := by
  rw [Q.perp_perp_eq_sup,Q.isMetric_iff_radical_eq_bot.mp nd,sup_bot_eq]

theorem IsIsotropic.reduction_isMetric_iff (h : Q.IsIsotropic H) :
    h.reduction.IsMetric ↔ Q.radical ≤ H := by
  constructor
  · intro nd x hx
    let a : Q.perp H := ⟨x,Q.radical_le_perp H hx⟩
    change a ∈ H.subgroupOf (Q.perp H)
    apply (QuotientGroup.eq_one_iff a).mp
    apply nd
    intro y
    exact QuotientGroup.induction_on y fun b => (Q.mem_radical x).mp hx b.val
  · intro incl x
    refine QuotientGroup.induction_on x ?_
    intro a ha
    apply (QuotientGroup.eq_one_iff a).mpr
    change a.val ∈ H
    apply (Q.perp_perp_eq_sup H).le.trans (sup_le le_rfl incl)
    exact Q.mem_perp.mpr fun y hy => ha (QuotientGroup.mk (⟨y,hy⟩ : Q.perp H))

theorem IsIsotropic.reduction_isMetric (h : Q.IsIsotropic H) (nd : Q.IsMetric) :
    h.reduction.IsMetric :=
  h.reduction_isMetric_iff.mpr ((Q.isMetric_iff_radical_eq_bot.mp nd).le.trans bot_le)

theorem IsIsotropic.isMetric_iff (h : Q.IsIsotropic H) :
    Q.IsMetric ↔ h.reduction.IsMetric ∧ Disjoint Q.radical H := by
  rw [h.reduction_isMetric_iff,disjoint_iff,Q.isMetric_iff_radical_eq_bot]
  exact ⟨fun e => by simp [e],fun ⟨le,t⟩ => (inf_eq_left.mpr le).symm.trans t⟩

theorem IsIsotropic.card_reduction_mul_sq (h : Q.IsIsotropic H) (nd : Q.IsMetric) :
    Nat.card (Q.Reduction H) * (Nat.card H)^2 = Nat.card G := by
  rw [pow_two, ← mul_assoc, h.card_reduction_mul, nd.card_perp_mul]

end CatLib.PreMetricForm
