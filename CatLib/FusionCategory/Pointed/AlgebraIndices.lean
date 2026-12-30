/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:38:40 +08:00
-/
module

public import CatLib.FusionCategory.CondensableIndex
public import CatLib.FusionCategory.Pointed.AlgebraIntervals
public import Mathlib.GroupTheory.Nilpotent

/-! # Indices and covers in a pointed étale interval

For any pointed endpoint each earlier algebra is pointed. Relative
Frobenius–Perron dimensions are subgroup indices, and an inclusion
admits no proper intermediate étale algebra exactly at prime index.
-/

@[expose] public section
noncomputable section
namespace CatLib.CondensableAlgebraClass
open CategoryTheory MonoidalCategory PointedBraiding
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C]
    {x y : CondensableAlgebraClass k C}

theorem fpIndex_eq_relIndex (le : x ≤ y) (p : pointedPart y = y) :
    fpIndex x y = (support x).val.relIndex (support y).val := by
  have card := Subgroup.relIndex_mul_card (support x).val (support y).val
  rw [inf_eq_left.mpr (show (support x).val ≤ (support y).val from support_mono le)] at card
  rw [fpIndex, div_eq_iff x.fpDim_pos.ne', (pointedPart_eq_self_iff y).mp p,
    (pointedPart_eq_self_iff x).mp (pointedPart_eq_of_le le p)]
  exact_mod_cast card.symm

/-- Any external identification of the group gives the same index. -/
theorem fpIndex_pointedIntervalOfEq (z : CondensableAlgebraClass k C)
    {H : Subgroup (Skeleton C)ˣ} (eq : (support (pointedPart z)).val = H)
    {a b : Set.Iic (pointedPart z)} (h : a ≤ b) :
    fpIndex a.val b.val =
      (pointedIntervalOfEq z eq a).relIndex (pointedIntervalOfEq z eq b) := by
  rw [fpIndex_eq_relIndex h (pointedPart_eq_of_le b.property (pointedPart_idem z)),
    ← Subgroup.relIndex_map_map_of_injective _ _ H.subtype_injective,
    pointedIntervalOfEq_map, pointedIntervalOfEq_map]

theorem covBy_pointedPart_iff (h : x ≤ pointedPart y) :
    x ⋖ pointedPart y ↔ ((support x).val.relIndex (support (pointedPart y)).val).Prime :=
  (covBy_iff_coatom_Iic h).trans
    (((pointedInterval y).isCoatom_iff ⟨x, h⟩).symm.trans
      (Subgroup.isCoatom_iff_index_prime _))

theorem covBy_iff_relIndex_prime (le : x ≤ y) (p : pointedPart y = y) :
    x ⋖ y ↔ ((support x).val.relIndex (support y).val).Prime := by
  have h : x ≤ pointedPart y := by rw [p]; exact le
  simpa only [p] using covBy_pointedPart_iff h

/-- A cover below a pointed endpoint is precisely a step of prime
index. The prime is invertible in the base field. -/
theorem covBy_iff_prime_fpIndex (le : x ≤ y) (p : pointedPart y = y) :
    x ⋖ y ↔ ∃ q : ℕ, q.Prime ∧ (q : k) ≠ 0 ∧ fpIndex x y = q := by
  let := finiteUnits k C
  rw [covBy_iff_relIndex_prime le p, fpIndex_eq_relIndex le p]
  constructor
  · intro prime
    refine ⟨_, prime, ?_, rfl⟩
    have good : (support y).val ≤ primeToCharSubgroup k (Skeleton C)ˣ := by
      rw [← p, support_pointedPart]
      exact inf_le_right
    intro h
    apply (le_primeToCharSubgroup_iff _).mp good
    rw [← Subgroup.relIndex_mul_card (support x).val (support y).val, Nat.cast_mul, h, zero_mul]
  · rintro ⟨q, prime, _, eq⟩
    exact (Nat.cast_injective (R := ℝ) eq).symm ▸ prime

/-- For a pointed endpoint the support subgroup can be read directly,
without first forming the pointed part. -/
def pointedIntervalOfPointed (p : pointedPart y = y) :
    Set.Iic y ≃o Subgroup (support y).val :=
  (Set.orderIsoOfEq _ _ (congrArg Set.Iic p.symm)).trans
    (pointedIntervalOfEq y (congrArg (fun w => (support w).val) p))

/-- A relative version of the subgroup correspondence. Intermediate
connected étale algebras between x and a pointed y correspond to
subgroups of the quotient of their invertible supports. -/
def relativePointedInterval (le : x ≤ y) (p : pointedPart y = y) :
    Set.Icc x y ≃o
      Subgroup ((support y).val ⧸ (support x).val.subgroupOf (support y).val) := by
  let e := pointedIntervalOfPointed p
  let f : Set.Icc x y ≃o Set.Ici (e ⟨x, le⟩) :=
    { toFun z := ⟨e ⟨z.val, z.property.2⟩, e.monotone (show (⟨x, le⟩ : Set.Iic y) ≤ ⟨z.val, z.property.2⟩ from z.property.1)⟩
      invFun w := ⟨(e.symm w.val).val, (show (⟨x, le⟩ : Set.Iic y) ≤ e.symm w.val from e.le_symm_apply.mpr w.property),
        (e.symm w.val).property⟩
      left_inv z := Subtype.ext (congrArg (fun u : Set.Iic y => u.val) (e.symm_apply_apply ⟨z.val, z.property.2⟩))
      right_inv w := Subtype.ext (e.apply_symm_apply w.val)
      map_rel_iff' := fun {a b} => show
        e ⟨a.val, a.property.2⟩ ≤ e ⟨b.val, b.property.2⟩ ↔
          (⟨a.val, a.property.2⟩ : Set.Iic y) ≤ ⟨b.val, b.property.2⟩ from e.map_rel_iff }
  exact f.trans (QuotientGroup.comapMk'OrderIso _).symm

theorem fpIndex_relativePointedInterval (le : x ≤ y) (p : pointedPart y = y)
    (z : Set.Icc x y) :
    fpIndex x z.val = Nat.card (relativePointedInterval le p z) := by
  let H := (support x).val.subgroupOf (support y).val
  change fpIndex x z.val = Nat.card (((support z.val).val.subgroupOf (support y).val).map
    (QuotientGroup.mk' H))
  rw [fpIndex_eq_relIndex z.property.1 (pointedPart_eq_of_le z.property.2 p),
    ← Subgroup.relIndex_ker, QuotientGroup.ker_mk']
  exact congrArg (Nat.cast : ℕ → ℝ) (Subgroup.relIndex_subgroupOf
    (show (support z.val).val ≤ (support y).val from support_mono z.property.2)).symm

/-- Every divisor of a pointed relative index is realized by an
intermediate connected étale algebra, with no restriction on order. -/
theorem exists_intermediate_iff_dvd (le : x ≤ y) (p : pointedPart y = y) (n : ℕ) :
    (∃ z, x ≤ z ∧ z ≤ y ∧ fpIndex x z = n) ↔
      n ∣ (support x).val.relIndex (support y).val := by
  let := finiteUnits k C
  constructor
  · rintro ⟨z, h, g, e⟩
    rw [fpIndex_eq_relIndex h (pointedPart_eq_of_le g p)] at e
    rw [← Nat.cast_injective (R := ℝ) e]
    exact ⟨_, (Subgroup.relIndex_mul_relIndex _ _ _ (support_mono h) (support_mono g)).symm⟩
  · intro d
    let Q := (support y).val ⧸ (support x).val.subgroupOf (support y).val
    obtain ⟨L, h, _⟩ := Group.IsNilpotent.exists_normal_card_eq_of_dvd_card
      (show n ∣ Nat.card Q from d)
    obtain ⟨z, e⟩ := (relativePointedInterval le p).surjective L
    exact ⟨z.val, z.property.1, z.property.2, by rw [fpIndex_relativePointedInterval le p z, e, h]⟩

end CatLib.CondensableAlgebraClass
