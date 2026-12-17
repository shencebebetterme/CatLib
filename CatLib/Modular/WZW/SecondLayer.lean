/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:24:57 +08:00
-/
module

public import CatLib.Modular.WZW.SecondLayerFold
public import CatLib.Modular.WZW.ClosedOrbit
public import CatLib.Modular.WZW.AdditiveGenerators

/-! # Linkage through level `k+2`

If the highest root has Dynkin coordinates at most one, folding by the
top affine reflection is enough to reach the closed dominant chamber.
A nonzero coroot translation has some root pairing of size at least two,
whereas a folded point has highest-root coordinate strictly below κ.
Thus each nonsingleton orbit consists of a level-`k` label and its
translate by the highest long root. This includes every exceptional type.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open RootPairing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable (t : DynkinType) (k : ℕ)
local notation "P" => t.rootPairing ℝ
local notation "B" => t.base ℝ
local notation "L" => t.levelForm.lattice
local notation "A" => Weight t (k+2)
local notation "κ" => (t.shiftedLevel k : ℝ)

/-- Possible pairs of highest weights related by reflection across the first wall. -/
def SecondLinked (a b : A) : Prop :=
  a = b ∨ (t.level b.val = k ∧ a.val = b.val + t.adjointLabel) ∨
    (t.level a.val = k ∧ b.val = a.val + t.adjointLabel)

theorem secondFold_eq_iff (a b : A) :
    t.secondFold k a = t.secondFold k b ↔ t.SecondLinked k a b := by
  have pair (x y : A) (hx : t.level x.val = k+2) (hy : t.level y.val ≠ k+2)
      (e : t.secondFold k x = t.secondFold k y) :
      t.level y.val = k ∧ x.val = y.val + t.adjointLabel := by
    have h : x.val = y.val + t.adjointLabel := by
      ext i
      have hi := congrArg (fun z => t.dynkinCoordinates z i) e
      simp only [t.secondFold_coord, hx, ite_true, hy, ite_false] at hi
      rw [Pi.add_apply]
      omega
    rw [h, t.level_add, t.level_adjointLabel] at hx
    exact ⟨by omega,h⟩
  have rev (x y : A) (hy : t.level y.val = k) (e : x.val = y.val + t.adjointLabel) :
      t.secondFold k x = t.secondFold k y := by
    have hx : t.level x.val = k+2 := by rw [e, t.level_add, t.level_adjointLabel, hy]
    apply t.dynkinCoordinates.injective
    ext i
    rw [t.secondFold_coord, t.secondFold_coord, ite_eq_left hx,
      ite_eq_right (show t.level y.val ≠ k+2 by omega), e, Pi.add_apply]
    omega
  constructor
  · intro e
    by_cases ha : t.level a.val = k+2
    · by_cases hb : t.level b.val = k+2
      · rw [secondFold, secondFold, ite_eq_left ha, ite_eq_left hb] at e
        exact Or.inl (Weight.shifted_injective (sub_left_inj.mp e))
      · exact Or.inr (Or.inl (pair a b ha hb e))
    · by_cases hb : t.level b.val = k+2
      · exact Or.inr (Or.inr (pair b a hb ha e.symm))
      · rw [secondFold, secondFold, ite_eq_right ha, ite_eq_right hb] at e
        exact Or.inl (Weight.shifted_injective e)
  · rintro (rfl|⟨hy,e⟩|⟨hx,e⟩)
    · rfl
    · exact rev a b hy e
    · exact (rev b a hx e).symm

private theorem root_le_top {x : L} (hx : ∀ i, 0 ≤ t.dynkinCoordinates x i)
    (i : (t.realisation ℝ).idx) :
    |(P).root' i x| ≤ (P).root' t.highestIndex x := by
  let := Fintype.ofFinite (t.realisation ℝ).idx
  have hd : ∀ j ∈ (B).support, 0 ≤ (P).root' j x := by
    intro j hj
    obtain ⟨m,hm⟩ := (t.simpleIndex ℝ).surjective ⟨j,hj⟩
    rw [← show (t.simpleIndex ℝ m).val = j from congrArg Subtype.val hm]
    have hi : 0 ≤ (t.dynkinCoordinates x m : ℝ) := by exact_mod_cast hx m
    rw [t.dynkinCoordinates_apply, t.levelForm.symmetric.eq, t.levelForm_simple] at hi
    exact nonneg_of_mul_nonneg_right hi
      (by exact_mod_cast (t.corootScale_pos m : 0 < t.lacing / t.d m))
  let := (P).indexNeg
  have h := root'_le_root'_highestRoot hd (-i)
  simp only [root', root_neg_index, map_neg, LinearMap.neg_apply] at h
  exact abs_le.mpr ⟨neg_le.mp h, root'_le_root'_highestRoot hd i⟩

private theorem dominant_orbit_unique {x y : L} (hx : ∀ i, 0 ≤ t.dynkinCoordinates x i)
    (hy : ∀ i, 0 ≤ t.dynkinCoordinates y i)
    (hxy : (P).root' t.highestIndex x + (P).root' t.highestIndex y < (κ) * 2)
    (w : t.WeylGroup) (h : (κ)⁻¹ • (x.val - w.val y.val) ∈ (P).corootSpan ℤ) :
    x = y := by
  have hp : 0 < (κ) := by exact_mod_cast t.shiftedLevel_pos k
  have hz : (κ)⁻¹ • (x.val - w.val y.val) = 0 := by
    refine (P).eq_zero_of_mem_corootSpan_of_forall_abs_root'_lt_two h fun i => ?_
    obtain ⟨j,hj⟩ := (P).exists_root'_apply_eq_of_mem_closure_range_coreflection w.property i
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hp), inv_mul_lt_iff₀ hp,
      map_sub, hj]
    exact (abs_sub _ _).trans_lt ((add_le_add (t.root_le_top hx i)
      (t.root_le_top hy j)).trans_lt hxy)
  have e : w.val y = x.val :=
    (sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (inv_ne_zero hp.ne'))).symm
  exact t.dominant_unique y x w e hy hx

theorem affineRelated_iff_secondLinked (ht : ∀ i, t.adjointLabel i ≤ 1) (a b : A) :
    (∃ w, t.affineRelated k w a.val b.val) ↔ t.SecondLinked k a b := by
  let := t.levelForm.quotientAction (t.shiftedLevel k)
  let q : (L) → t.LevelGroup k := Submodule.Quotient.mk
  obtain ⟨u,hu⟩ := t.secondFold_mod k a
  obtain ⟨v,hv⟩ := t.secondFold_mod k b
  rw [← t.secondFold_eq_iff]
  constructor
  · rintro ⟨w,hw⟩
    by_cases h : t.level a.val ≠ k+2 ∧ t.level b.val ≠ k+2
    · have ha : t.level a.val ≤ k+1 := Nat.le_of_lt_succ (lt_of_le_of_ne a.property h.1)
      have hb : t.level b.val ≤ k+1 := Nat.le_of_lt_succ (lt_of_le_of_ne b.property h.2)
      have e : (⟨a.val,ha⟩ : Weight t (k+1)) = ⟨b.val,hb⟩ :=
        Classical.byContradiction fun ne => t.closed_orbit_ne k ne w hw
      exact congrArg (t.secondFold k) (Subtype.ext
        (congrArg (fun x : Weight t (k+1) => x.val) e))
    have small : (P).root' t.highestIndex (t.secondFold k a) +
        (P).root' t.highestIndex (t.secondFold k b) < (κ) * 2 := by
      by_cases ha : t.level a.val = k+2
      · rw [t.secondFold_level k a ha]
        linarith [t.secondFold_bound k b]
      · have hb : t.level b.val = k+2 := Classical.byContradiction fun hb => h ⟨ha,hb⟩
        rw [t.secondFold_level k b hb]
        linarith [t.secondFold_bound k a]
    let z := u * w * v⁻¹
    have eq : q (t.secondFold k a) = z • q (t.secondFold k b) := by
      unfold q
      rw [hu,hv,show z = u * w * v⁻¹ from rfl,mul_smul,inv_smul_smul,mul_smul,
        (t.affineRelated_iff k _ _ _).mp hw]
    exact t.dominant_orbit_unique k (t.secondFold_dominant k ht a)
      (t.secondFold_dominant k ht b) small z
        ((t.levelForm.period (B) _ _ (t.onLattice z (t.secondFold k b))).mp eq)
  · intro e
    refine ⟨u⁻¹ * v,(t.affineRelated_iff k _ _ _).mpr ?_⟩
    rw [mul_smul, ← hv, ← e, hu, inv_smul_smul]

theorem first_wall_isolated (ht : ∀ i, t.adjointLabel i ≤ 1)
    (a b : A) (ha : t.level a.val = k+1) (w : t.WeylGroup)
    (h : t.affineRelated k w a.val b.val) : a = b := by
  rcases (t.affineRelated_iff_secondLinked k ht a b).mp ⟨w,h⟩ with e|⟨hb,e⟩|⟨he,_⟩
  · exact e
  · rw [e,t.level_add,t.level_adjointLabel] at ha
    omega
  · omega

/-- In the outer layer the only possible other member of the block
is the result of subtracting the highest root. -/
theorem second_layer_partner (ht : ∀ i, t.adjointLabel i ≤ 1)
    (a b : A) (ha : t.level a.val = k+2) (hne : a ≠ b) :
    (∃ w, t.affineRelated k w a.val b.val) ↔
      t.level b.val = k ∧ a.val = b.val + t.adjointLabel := by
  rw [t.affineRelated_iff_secondLinked k ht, SecondLinked, or_iff_right hne,
    or_iff_left (fun h => by have := h.1; omega)]

theorem second_layer_isolated (ht : ∀ i, t.adjointLabel i ≤ 1)
    (a b : A) (ha : t.level a.val = k+2) (hs : ¬ t.adjointLabel ≤ a.val)
    (w : t.WeylGroup) (h : t.affineRelated k w a.val b.val) : a = b := by
  by_contra ne
  obtain ⟨_,e⟩ := (t.second_layer_partner k ht a b ha ne).mp ⟨w,h⟩
  exact hs (by rw [e]; intro i; simp)

end CatLib.WZW.DynkinType
