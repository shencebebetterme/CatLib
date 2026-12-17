/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:29:49 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.RootHeight
public import Mathlib.Data.Nat.Factorization.Basic

/-! # Pivotal height of a cyclic root cover

For every positive integer `N`, the height of the root cover is the
minimum of the height of the base and the exponent of two in `N`.
A pivot whose slope is killed by a smaller power of two descends to
the base with the same bound on its slope. -/

@[expose] public section
noncomputable section
namespace CatLib.RootCover

open CategoryTheory MonoidalCategory FusionCenter IntrinsicSphericalization
open scoped CatLib.BalancedCover.Cover
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
variable {N : ℕ} [NeZero N]

/-- When projected pivotal components agree, the two ratios of traces agree. -/
theorem ratio_project (p : PivotalStructure (Cover C N)) (q : PivotalStructure C)
    (A : Cover C N) (h : component p A = q.iso.app A.obj) :
    pivotalDimension ℂ p (Aᘁ : Cover C N) / pivotalDimension ℂ p A =
    pivotalDimension ℂ q (A.objᘁ : C) / pivotalDimension ℂ q A.obj := by
  have d : (component p (Aᘁ : Cover C N)).hom = rightAdjointMate (component p A).inv :=
    congrArg Subtype.val (pivotal_dual_component p (Iso.ext (pivotal_unit_component p)) A)
  rw [component_dimension, component_dimension, d, h]
  change _ = quantumDimension ℂ (q.iso.hom.app (A.objᘁ : C)) / _
  rw [pivotal_dual_component q (Iso.ext (pivotal_unit_component q))]
  rfl

/-- Every slope bound on the base lifts through the forgetful functor. -/
theorem lift_slope_bound (q : PivotalStructure C) (m : ℕ) (hm : ∀ i, pivotalSlope ℂ q i ^ m = 1)
    (i : SimpleClass (Cover C N)) : pivotalSlope ℂ (liftPivot N q) i ^ m = 1 := by
  let := simple_underlying i.rep
  rw [pivotalSlope, ratio_project _ q i.rep (Iso.ext rfl)]
  have iso {X Y : C} (e : X ≅ Y) : pivotalDimension ℂ q X = pivotalDimension ℂ q Y :=
    congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (pivotalDimension_iso q e)
  have h := hm (SimpleClass.of i.rep.obj)
  rw [pivotalSlope, iso (SimpleClass.repOfIso i.rep.obj),
    ← iso (dualIso (SimpleClass.repOfIso i.rep.obj))] at h
  exact h

/-- Below the exponent of two of the root index, every slope bound on the
cover descends through the sphericalization. -/
theorem descend_slope_bound (p : PivotalStructure (Cover C N)) (m : ℕ)
    (hm : ∀ i, pivotalSlope ℂ p i ^ m = 1) (dvd : 2 * m ∣ N) :
    ∃ q : PivotalStructure C, ∀ i, pivotalSlope ℂ q i ^ m = 1 := by
  obtain ⟨c,hc,_,e⟩ := sign_component_of_slope p m hm
  have h : c ^ N = 1 := orderOf_dvd_iff_pow_eq_one.mp
    ((orderOf_dvd_of_pow_eq_one hc).trans dvd)
  rw [h, one_smul] at e
  let q := BalancedCover.descend (restrict p) e
  refine ⟨q, fun i => ?_⟩
  let A := normalized N (show BalancedCover.Cover C from ⟨i.rep, BalancedCover.lift C i.rep⟩)
  let : Simple A.obj := inferInstanceAs (Simple i.rep)
  let := simple_of_underlying A
  have v := ratio_pow p m hm A
  rw [ratio_project p q A (Iso.ext rfl)] at v
  exact v

variable (C N)

/-- The full root formula, including pivotal bases and indices with odd factors. -/
theorem height_eq_min :
    pivotalHeight (Cover C N) = min (pivotalHeight C) (N.factorization 2 : ℕ∞) := by
  apply le_antisymm
  · apply le_min
    · by_cases top : pivotalHeight C = ⊤
      · rw [top]; exact le_top
      obtain ⟨r,hr⟩ := ENat.ne_top_iff_exists.mp top
      obtain ⟨q,hq⟩ := (pivotalHeight_le_iff C r).mp hr.ge
      rw [← hr]
      exact (pivotalHeight_le_iff _ r).mpr ⟨liftPivot N q, lift_slope_bound q _ hq⟩
    · have fin : pivotalHeight (Cover C N) ≠ ⊤ := fun h =>
        (pivotalHeight_eq_top_iff _).mp h ⟨pivotal C N⟩
      obtain ⟨r,hr⟩ := ENat.ne_top_iff_exists.mp fin
      have dvd := pivotalHeight_dvd _ hr.le (pivotal C N)
      rw [canonical_order] at dvd
      rw [← hr, Nat.cast_le]
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (NeZero.ne N)).mp dvd
  · by_contra! lt
    obtain ⟨r,hr⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt (lt.trans_le le_top))
    rw [← hr, lt_min_iff, Nat.cast_lt] at lt
    obtain ⟨p,hp⟩ := (pivotalHeight_le_iff _ r).mp hr.ge
    have dvd : 2 * 2 ^ r ∣ N := by
      rw [← pow_succ']
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (NeZero.ne N)).mpr lt.2
    exact lt.1.not_ge ((pivotalHeight_le_iff C r).mpr (descend_slope_bound p _ hp dvd))

end CatLib.RootCover
