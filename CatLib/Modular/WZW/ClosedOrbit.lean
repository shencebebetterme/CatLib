/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:54:08 +08:00
-/
module

public import CatLib.Modular.WZW.Reduction
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Uniqueness of shifted labels through the first affine wall

A shifted dominant integral label has all simple coordinates positive.
The only boundary it can meet is the highest-root wall. Move the input
slightly towards the origin. If its image leaves the open alcove, reflect
that image back across the highest-root wall. This reflection fixes the
boundary value, and freeness on the open alcove gives uniqueness.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open RootPairing Filter
open scoped Topology Classical
set_option backward.isDefEq.respectTransparency false
variable (t : DynkinType)
local notation "V" => Fin t.rank → ℝ
local notation "P" => t.rootPairing ℝ
local notation "B" => t.base ℝ

private def NearAlcove (x : V) : Prop :=
  (∀ i ∈ (B).support, 0 < (P).root' i x) ∧ ((P).root' (B).highestRoot) x ≤ 1

private theorem near_shifted (k : ℕ) (a : Weight t (k+1)) :
    t.NearAlcove ((t.shiftedLevel k : ℝ)⁻¹ • (a.shifted : V)) := by
  have hp : 0 < (t.shiftedLevel k : ℝ) := by exact_mod_cast t.shiftedLevel_pos k
  constructor
  · intro j hj
    obtain ⟨i,hi⟩ := (t.simpleIndex ℝ).surjective ⟨j,hj⟩
    rw [map_smul, smul_eq_mul, mul_pos_iff_of_pos_left (inv_pos.mpr hp)]
    have hs := (t.simple_pos_iff a.shifted i).mpr (by rw [a.coordinates_shifted]; omega)
    simpa only [hi] using hs
  · rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ hp, mul_one, highestRoot_apply]
    simp only [← dynkinCoordinates_apply, Weight.coordinates_shifted, Int.cast_add,
      Int.cast_natCast, Int.cast_one, mul_add, mul_one, Finset.sum_add_distrib]
    have ha : (t.level a.val : ℝ) ≤ k+1 := by exact_mod_cast a.property
    simp only [level, Nat.cast_sum, Nat.cast_mul] at ha
    unfold shiftedLevel dualCoxeter
    push_cast
    linarith

private theorem along_pos {x : V} (f : (V) ≃ᵃ[ℝ] (V)) (h : t.NearAlcove (f x)) :
    ∀ᶠ u : ℝ in 𝓝[<] 1, ∀ i ∈ (B).support, 0 < (P).root' i (f (u • x)) := by
  apply (Set.Finite.eventually_all (Set.toFinite (B).support)
    (p := fun i (u : ℝ) => 0 < (P).root' i (f (u • x)))).mpr
  intro i hi
  have hc : Continuous fun u : ℝ => (P).root' i (f (u • x)) :=
    ((P).root' i).continuous_of_finiteDimensional.comp
      (f.continuous_of_finiteDimensional.comp (continuous_id.smul continuous_const))
  exact hc.continuousWithinAt.eventually (lt_mem_nhds (by simpa using h.1 i hi))

private theorem along_interior {x : V} (h : t.NearAlcove x) :
    ∀ᶠ u : ℝ in 𝓝[<] 1, u • x ∈ (P).fundamentalAlcove (B) := by
  have hp : ∀ᶠ u : ℝ in 𝓝[<] 1, 0 < u :=
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)
  filter_upwards [hp, self_mem_nhdsWithin] with u hu hu'
  change u < 1 at hu'
  rw [mem_fundamentalAlcove]
  constructor
  · intro i hi
    rw [map_smul, smul_eq_mul]
    exact mul_pos hu (h.1 i hi)
  · rw [map_smul, smul_eq_mul]
    exact (mul_le_of_le_one_right hu.le h.2).trans_lt hu'

private theorem near_unique {x : V} {f : (V) ≃ᵃ[ℝ] (V)}
    (hx : t.NearAlcove x) (hf : f ∈ (P).affineWeylGroup) (hy : t.NearAlcove (f x)) :
    f x = x := by
  let := Fintype.ofFinite (t.realisation ℝ).idx
  have ex := t.along_interior hx
  have ey := t.along_pos f hy
  rcases hy.2.lt_or_eq with hy' | hy'
  · have hc : Continuous fun u : ℝ => ((P).root' (B).highestRoot) (f (u • x)) :=
      ((P).root' (B).highestRoot).continuous_of_finiteDimensional.comp
        (f.continuous_of_finiteDimensional.comp (continuous_id.smul continuous_const))
    have eh : ∀ᶠ u : ℝ in 𝓝[<] 1, ((P).root' (B).highestRoot) (f (u • x)) < 1 :=
      hc.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hy'))
    obtain ⟨u,hu,hv,hw⟩ := (ex.and (ey.and eh)).exists
    rw [eq_one_of_mem_affineWeylGroup_of_apply_mem_fundamentalAlcove (B) hf hu ((mem_fundamentalAlcove _ _).mpr ⟨hv,hw⟩)]
    rfl
  let r := (B).affineSimpleReflection none
  have hr : r (f x) = f x := by
    dsimp only [r]
    rw [Base.affineSimpleReflection_apply, Base.affineSimpleRoot_none, hy',
      sub_self, zero_smul, sub_zero]
  have hy'': t.NearAlcove ((r*f) x) := by change t.NearAlcove (r (f x)); rwa [hr]
  obtain ⟨u,hu,hv,hw⟩ := (ex.and (ey.and (t.along_pos (r*f) hy''))).exists
  have hne : ((P).root' (B).highestRoot) (f (u • x)) ≠ 1 := by
    simpa using (P).root'_apply_ne_intCast_of_mem_affineWeylGroup hf
      (root'_ne_intCast_of_mem_fundamentalAlcove hu) (B).highestRoot (1 : ℤ)
  rcases lt_or_gt_of_ne hne with he | he
  · rw [eq_one_of_mem_affineWeylGroup_of_apply_mem_fundamentalAlcove (B) hf hu ((mem_fundamentalAlcove _ _).mpr ⟨hv,he⟩)]
    rfl
  have ht : ((P).root' (B).highestRoot) ((r*f) (u • x)) < 1 := by
    change ((P).root' (B).highestRoot) (r (f (u • x))) < 1
    apply sub_pos.mp
    have er := (B).affineSimpleRoot_affineSimpleReflection none (f (u • x))
    rw [Base.affineSimpleRoot_none, Base.affineSimpleRoot_none] at er
    unfold r
    rw [er]
    exact neg_pos.mpr (sub_neg.mpr he)
  have e := eq_one_of_mem_affineWeylGroup_of_apply_mem_fundamentalAlcove (B)
    (mul_mem ((B).affineSimpleReflection_mem_affineWeylGroup none) hf) hu ((mem_fundamentalAlcove _ _).mpr ⟨hw,ht⟩)
  exact hr.symm.trans (congrArg (fun g : (V) ≃ᵃ[ℝ] (V) => g x) e)

theorem closed_orbit_ne (k : ℕ) {a b : Weight t (k+1)} (hab : a ≠ b) (w : t.WeylGroup) :
    ¬ t.affineRelated k w a.val b.val := by
  intro hz
  let c := (t.shiftedLevel k : ℝ)⁻¹
  let z := c • ((a.shifted : V) - w.val b.shifted)
  let f := AffineEquiv.constVAdd ℝ (V) z * w.val.toAffineEquiv
  have mem : f ∈ (P).affineWeylGroup :=
    mul_mem ((P).constVAdd_mem_affineWeylGroup hz) ((P).toAffineEquiv_mem_affineWeylGroup w.property)
  have fm : f (c • (b.shifted : V)) = c • (a.shifted : V) := by
    change z + w.val (c • (b.shifted : V)) = _
    unfold z
    rw [map_smul, smul_sub, sub_add_cancel]
  have he := t.near_unique (t.near_shifted k b) mem (by rw [fm]; exact t.near_shifted k a)
  have hc : c ≠ 0 := inv_ne_zero (by exact_mod_cast (t.shiftedLevel_pos k).ne')
  apply hab
  exact Weight.shifted_injective (Subtype.ext (smul_right_injective (V) hc (fm.symm.trans he)))

end CatLib.WZW.DynkinType
