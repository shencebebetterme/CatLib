/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:40:28 +08:00
-/
module

public import CatLib.Modular.WZW.LongestAction
public import CatLib.Modular.WZW.AlcoveCharacter
public import CatLib.Modular.WZW.Comarks

/-! # Dominant representatives and the size of shifted weights

Moving a weight to the dominant chamber increases its integral height
and never decreases its level. Applied to a translate of the Weyl
vector this gives sharp bounds on both gradings.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open QuantumGroup QuantumGroup.Lusztig WeightModule WeightModule.Weyl
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable (t : DynkinType)
local notation "I" => Fin t.rank
local notation "L" => t.levelForm.lattice

/-- The level functional extends to the entire integral weight lattice. -/
def signedLevel : (I → ℤ) →+ ℤ where
  toFun a := ∑ i, a i * t.comark i
  map_zero' := by simp
  map_add' a b := by simp [add_mul, Finset.sum_add_distrib]

theorem signedLevel_simple (i : I) : 0 ≤ t.signedLevel (t.cartan i) :=
  t.comarkPairing_nonneg i

theorem signedLevel_cast (a : I → ℕ) :
    t.signedLevel (fun i => (a i : ℤ)) = (t.level a : ℤ) := by
  simp [signedLevel, level, mul_comm]

theorem coordinates_add (x y : L) :
    t.dynkinCoordinates (x+y) = t.dynkinCoordinates x + t.dynkinCoordinates y := by
  ext i
  apply Int.cast_injective (α := ℝ)
  rw [Pi.add_apply, Int.cast_add, dynkinCoordinates_apply, dynkinCoordinates_apply,
    dynkinCoordinates_apply, Submodule.coe_add, LinearMap.map_add₂]

/-- Action of the finite Weyl group on the unshifted integral lattice. -/
def onLattice (w : t.WeylGroup) (x : L) : L := ⟨w.val x,t.levelForm.stable w x⟩

@[simp] theorem onLattice_one (x : L) : t.onLattice 1 x = x := rfl

theorem onLattice_mul (v w : t.WeylGroup) (x : L) :
    t.onLattice (v*w) x = t.onLattice v (t.onLattice w x) := rfl

theorem onLattice_word (k : ℕ) (l : List I) (x : L) :
    t.dynkinCoordinates (t.onLattice (t.weylEquiv (t.wordEval l)) x) =
      Weyl.degree (t.quantumDatum k) l (t.dynkinCoordinates x) := by
  ext i
  apply Int.cast_injective (α := ℝ)
  rw [t.degree_word_form, Equiv.symm_apply_apply, t.dynkinCoordinates_apply]
  rfl

private theorem raise_weight (x : L) (i : I) (hi : t.dynkinCoordinates x i < 0) :
    ∃ w : t.WeylGroup, t.signedLevel (t.dynkinCoordinates x) ≤
        t.signedLevel (t.dynkinCoordinates (t.onLattice w x)) ∧
      t.height (t.dynkinCoordinates x) < t.height (t.dynkinCoordinates (t.onLattice w x)) := by
  refine ⟨t.weylEquiv (t.wordEval [i]), ?_⟩
  rw [t.onLattice_word 0, degree_cons, degree_nil]
  change t.signedLevel _ ≤ t.signedLevel
      (t.dynkinCoordinates x - t.dynkinCoordinates x i • t.cartan i) ∧
    t.height _ < t.height (t.dynkinCoordinates x - t.dynkinCoordinates x i • t.cartan i)
  rw [map_sub, map_zsmul, map_sub, map_zsmul, height_simple, smul_eq_mul, smul_eq_mul]
  have hp : 0 < (t.d i : ℤ) * 2 := by have := t.d_pos i; positivity
  have e := mul_nonpos_of_nonpos_of_nonneg hi.le (t.signedLevel_simple i)
  have f := mul_neg_of_neg_of_pos hi hp
  omega

private theorem maximize {W : Type} [Fintype W] (e : W) (lv ht : W → ℤ) (ok : W → Prop)
    (step : ∀ w, ¬ok w → ∃ u, lv w ≤ lv u ∧ ht w < ht u) :
    ∃ w, ok w ∧ lv e ≤ lv w ∧ ht e ≤ ht w := by
  let s := Finset.univ.filter (fun w => lv e ≤ lv w)
  have he : e ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl⟩
  obtain ⟨w,hw,hmax⟩ := Finset.exists_max_image s ht ⟨e,he⟩
  have hlev := (Finset.mem_filter.mp hw).2
  refine ⟨w, ?_, hlev, hmax _ he⟩
  by_contra h
  obtain ⟨u,hu,hu'⟩ := step w h
  exact hu'.not_ge (hmax u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlev.trans hu⟩))

theorem dominant_representative (x : L) :
    ∃ w : t.WeylGroup, (∀ i, 0 ≤ t.dynkinCoordinates (t.onLattice w x) i) ∧
      t.signedLevel (t.dynkinCoordinates x) ≤ t.signedLevel (t.dynkinCoordinates (t.onLattice w x)) ∧
      t.height (t.dynkinCoordinates x) ≤ t.height (t.dynkinCoordinates (t.onLattice w x)) := by
  let F := fun w : t.WeylGroup => t.dynkinCoordinates (t.onLattice w x)
  refine maximize (1 : t.WeylGroup) (fun w => t.signedLevel (F w))
    (fun w => t.height (F w)) (fun w => ∀ i, 0 ≤ F w i) ?_
  intro w hw
  obtain ⟨i,hi⟩ := not_forall.mp hw
  obtain ⟨v,hv,hv'⟩ := t.raise_weight (t.onLattice w x) i (lt_of_not_ge hi)
  exact ⟨v*w,hv,hv'⟩

theorem rho_bounds (w : t.WeylGroup) :
    t.signedLevel (t.dynkinCoordinates (t.onLattice w t.weylVector)) ≤
      t.signedLevel (t.dynkinCoordinates t.weylVector) ∧
    t.height (t.dynkinCoordinates (t.onLattice w t.weylVector)) ≤
      t.height (t.dynkinCoordinates t.weylVector) := by
  obtain ⟨v,hv,h₁,h₂⟩ := t.dominant_representative (t.onLattice w t.weylVector)
  have e := t.dominant_unique t.weylVector _ (v*w) rfl (by simp [weylVector]) hv
  rw [e] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem rho_height_eq (w : t.WeylGroup)
    (h : t.height (t.dynkinCoordinates t.weylVector) ≤
      t.height (t.dynkinCoordinates (t.onLattice w t.weylVector))) :
    w = 1 := by
  have hd : ∀ i, 0 ≤ t.dynkinCoordinates (t.onLattice w t.weylVector) i := by
    intro i
    by_contra! hi
    obtain ⟨v,_,hv⟩ := t.raise_weight _ i hi
    exact hv.not_ge ((t.rho_bounds (v*w)).2.trans h)
  have e := t.dominant_unique t.weylVector _ w rfl (by simp [weylVector]) hd
  refine (t.orbit_unique 0 (Weight.vacuum t 0) (Weight.vacuum t 0) w 1 ?_).2
  rw [Weight.shifted_vacuum, show w.val t.weylVector = (1 : t.WeylGroup).val t.weylVector
    from congrArg Subtype.val e, sub_self, smul_zero]
  exact Submodule.zero_mem _

end CatLib.WZW.DynkinType
