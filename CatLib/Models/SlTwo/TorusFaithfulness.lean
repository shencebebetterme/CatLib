/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:45:17 +08:00
-/
module

public import CatLib.ModularFunctor.TorusFaithfulness
public import CatLib.Models.SlTwo.CategoricalADE
public import CatLib.Models.SlTwo.Bracket

/-! # Asymptotic faithfulness of the SU(2) projective torus representations
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2
open CategoryTheory Matrix FusionCenter
open scoped MatrixGroups Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable (k : ℕ)
local instance torusLabels : Fintype (SimpleClass (SU2 k)) := Fintype.ofEquiv _ (labels k)
local notation "r" => RecouplingData.ribbon (data k)
local notation "L" => ribbonTwistLevelOver ℂ r

/-- The projective representation from the actual ribbon structure of SU(2). -/
abbrev torusAction : SL(2,ℤ) →* PGL(SimpleClass (SU2 k),ℂ) :=
  ribbonProjectiveRepresentationOver ℂ r (data k).modular

/-- Weights one and two detect the full twist period once both are present. -/
theorem twistLevel_eq (hk : 2 ≤ k) : L = 4 * (k+2) := by
  let z := Complex.exp (Real.pi * Complex.I / (2 * ((k : ℂ) + 2)))
  have hz : IsPrimitiveRoot z (4 * (k+2)) := by
    convert Complex.isPrimitiveRoot_exp (4 * (k+2)) (by omega) using 1
    unfold z
    congr 1
    push_cast
    field_simp
    ring
  have htw (a : Weight k) :
      twistScalar ℂ r (labels k a) = z ^ (a.val^2 + 2*a.val) := by
    rw [(data k).twistScalar_label]
    apply mul_left_cancel₀ (pow_ne_zero a.val (neg_ne_zero.mpr one_ne_zero) : (-1 : ℂ)^a.val ≠ 0)
    exact (Bracket.twistValue_casimir k a).symm
  apply Nat.dvd_antisymm
  · rw [ribbonTwistLevelOver_dvd_iff]
    intro i
    obtain ⟨a,rfl⟩ := (labels k).surjective i
    rw [htw, ← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  · have hp (a : Weight k) : (z ^ (a.val^2 + 2*a.val)) ^ L = 1 := by
      rw [← htw]
      exact (ribbonTwistLevelOver_dvd_iff ℂ r L).mp dvd_rfl _
    have h3 : (z^3)^L = 1 := hp ⟨1,by omega⟩
    have h8 : (z^8)^L = 1 := hp ⟨2,by omega⟩
    rw [← hz.pow_eq_one_iff_dvd]
    calc
      z^L = (z^8)^L * z^L := by rw [h8,one_mul]
      _ = ((z^3)^L)^3 := by rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_mul]; ring_nf
      _ = 1 := by rw [h3,one_pow]

theorem translation_order (hk : 2 ≤ k) :
    orderOf (torusAction k ModularGroup.T) = 4 * (k+2) :=
  (projectiveTranslationOrder ℂ r (data k).modular).trans (twistLevel_eq k hk)

/-- Every simple class is fixed by duality, so even at small levels
the centre acts trivially in the projective group. -/
theorem torusAction_center {g : SL(2,ℤ)} (hg : g ∈ Subgroup.center SL(2,ℤ)) :
    torusAction k g = 1 := by
  refine ribbon_projective_center ℂ r (data k).modular ?_ hg
  intro i
  obtain ⟨a,rfl⟩ := (labels k).surjective i
  exact label_dual k a

/-- A fixed noncentral integral mapping class acts nontrivially on the
torus state space at every sufficiently large level. -/
theorem torusAction_eventually {g : SL(2,ℤ)} (hg : g ∉ Subgroup.center SL(2,ℤ)) :
    ∃ n : ℕ, ∀ k ≥ n, torusAction k g ≠ 1 := by
  obtain ⟨B,hB⟩ := ribbon_projective_detects ℂ hg
  refine ⟨B+2,fun k hk => hB (C := SU2 k) (data k).ribbon (data k).modular ?_⟩
  rw [twistLevel_eq k (by omega)]
  omega

/-- The common projective kernel on any infinite set of levels is exactly
the centre of the modular group. -/
theorem torusAction_kernel {S : Set ℕ} (hs : S.Infinite) (g : SL(2,ℤ)) :
    (∀ k ∈ S, torusAction k g = 1) ↔ g ∈ Subgroup.center SL(2,ℤ) := by
  refine ⟨fun h => Classical.byContradiction fun hn => ?_, fun hg k _ => torusAction_center k hg⟩
  obtain ⟨n,hn'⟩ := torusAction_eventually hn
  obtain ⟨k,hk,hnk⟩ := hs.exists_gt n
  exact hn' k hnk.le (h k hk)

end CatLib.SlTwo.SU2
