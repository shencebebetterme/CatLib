/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:28:58 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.VacuumTrace

/-! # The remaining four-exceptional pentagons at vacuum boundary labels -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.NearGroup
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {I M G k : Type} [Field k] [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [AddCommGroup G] {N : Rules I M} (S : NearGroup N G) (R : N.Recoupling k)
set_option quotPrecheck false
local notation "ℓ" => S.line
local notation "X" => S.star
local notation "u" => N.unitSlot

local notation "J" => S.rotation R 0
local notation "V" => S.cup R 0
local notation "W" => S.cap R 0
local notation "Z" => S.core R
local notation "t₀" => S.cross R 0 0

theorem core_cup_turn (i l m n : M) :
    (∑ w, ∑ v, J i w * V v n * Z w v l m) =
      ∑ g, V l g * Z i g m n := by
  have eq := R.pentagon_at X X X X X X (ℓ 0) X X i u u l m n X
    (fun y w q v _ e _ => S.xx_left 0 y q e)
  simp only [S.sum_xxx,S.sum_xxg] at eq
  exact eq

theorem core_cap_turn (i j r l : M) :
    (∑ w, ∑ q, Z i j w q * W q r * J w l) =
      ∑ g, Z j r l g * W i g := by
  have eq := R.pentagon_at X X X X X X X X (ℓ 0) i j r l u u X
    (fun y w q v _ _ e => S.xx_right 0 y v e)
  simp only [S.sum_xxx,S.sum_xxg] at eq
  exact eq

variable [Fintype G] {S R} (h : S.Normal R)
  (vac : S.cross R 0 0 ≠ 0)
include h

theorem Normal.core_cup_capture (r n : M) :
    (∑ w, ∑ q, ∑ v, V w q * Z q r v n * W w v) +
      (∑ a, t₀ * S.middle R a r n * t₀) = 0 := by
  have eq := R.pentagon_slots X X X X X (ℓ 0) X (ℓ 0) X u u r u u n
  rw [S.sum_labels] at eq
  simp only [S.sum_xxx,S.sum_xxg,S.sum_xg,S.sum_gx] at eq
  have zero : ∀ f : M → k, N.slotSum (ℓ 0) (ℓ 0) X f = 0 := by
    intro f
    simp [Rules.slotSum,S.gg,S.star_ne]
  rw [zero] at eq
  change (∑ w, ∑ q, ∑ v, V w q * Z q r v n * W w v) +
      (∑ a, S.cross R 0 a * S.middle R a r n * S.cross R a 0) = 0 at eq
  simpa only [h.cross_zero,h.cross_right_zero] using eq

theorem Normal.core_cup_quadratic (r l m n : M) :
    (∑ w, ∑ q, ∑ v, V w q * Z q r v n * Z w v l m) +
      (∑ a, t₀ * S.middle R a r n * S.cup R a l m) = S.left R 0 r l * V m n := by
  have eq := R.pentagon_slots X X X X X (ℓ 0) X X X u u r l m n
  rw [S.sum_labels] at eq
  simp only [S.sum_xxx,S.sum_xxg,S.sum_xg,S.sum_gx] at eq
  change (∑ w, ∑ q, ∑ v, V w q * Z q r v n * Z w v l m) +
      (∑ a, S.cross R 0 a * S.middle R a r n * S.cup R a l m) = S.left R 0 r l * V m n at eq
  simpa only [h.cross_zero] using eq

theorem Normal.core_cap_quadratic (i j r n : M) :
    (∑ w, ∑ q, ∑ v, Z i j w q * Z q r v n * W w v) +
      (∑ a, S.cap R a i j * S.middle R a r n * t₀) = W j r * S.right R 0 i n := by
  have eq := R.pentagon_slots X X X X X X X (ℓ 0) X i j r u u n
  rw [S.sum_labels] at eq
  simp only [S.sum_xxx,S.sum_xxg,S.sum_xg,S.sum_gx] at eq
  change (∑ w, ∑ q, ∑ v, Z i j w q * Z q r v n * W w v) +
      (∑ a, S.cap R a i j * S.middle R a r n * S.cross R a 0) = W j r * S.right R 0 i n at eq
  simpa only [h.cross_right_zero] using eq

omit h in
theorem core_cubic (i j r l m n : M) :
    (∑ w, ∑ q, ∑ v, Z i j w q * Z q r v n * Z w v l m) +
      (∑ a, S.cap R a i j * S.middle R a r n * S.cup R a l m) = ∑ g, Z j r l g * Z i g m n := by
  have eq := R.pentagon_slots X X X X X X X X X i j r l m n
  rw [S.sum_labels] at eq
  simp only [S.sum_xxx,S.sum_xxg,S.sum_xg,S.sum_gx] at eq
  change (∑ w, ∑ q, ∑ v, Z i j w q * Z q r v n * Z w v l m) +
      (∑ a, S.cap R a i j * S.middle R a r n * S.cup R a l m) = ∑ g, Z j r l g * Z i g m n at eq
  exact eq

include vac

theorem Normal.core_cup_linear (l m : M) :
    (∑ w, ∑ q, ∑ v, V w q * J q v * Z w v l m) +
      (∑ a, t₀ * S.cup R a l m) = 0 := by
  have eq := R.pentagon_slots X X X X (ℓ 0) (ℓ 0) X X X u u u l m u
  rw [S.sum_labels] at eq
  simp only [S.sum_xxx,S.sum_xxg,S.sum_xg,S.sum_gx] at eq
  have zero : ∀ f : M → k, N.slotSum (ℓ 0) X (ℓ 0) f = 0 := by
    intro f
    simp [Rules.slotSum,S.gx,S.ne]
  rw [zero] at eq
  change (∑ w, ∑ q, ∑ v, V w q * J q v * Z w v l m) +
      (∑ a, S.cross R 0 a * S.XgX R a 0 * S.cup R a l m) = 0 at eq
  simpa only [h.cross_zero,h.cross_right_zero,h.mixed vac,S.gXg_zero,mul_one] using eq

theorem Normal.core_cap_linear (i j : M) :
    (∑ w, ∑ q, ∑ v, Z i j w q * J q v * W w v) +
      (∑ a, S.cap R a i j * t₀) = 0 := by
  have eq := R.pentagon_slots X X X X (ℓ 0) X X (ℓ 0) X i j u u u u
  rw [S.sum_labels] at eq
  simp only [S.sum_xxx,S.sum_xxg,S.sum_xg,S.sum_gx] at eq
  have zero : ∀ f : M → k, N.slotSum X (ℓ 0) (ℓ 0) f = 0 := by
    intro f
    simp [Rules.slotSum,S.xg,S.ne]
  rw [zero] at eq
  change (∑ w, ∑ q, ∑ v, Z i j w q * J q v * W w v) +
      (∑ a, S.cap R a i j * S.XgX R a 0 * S.cross R a 0) = 0 at eq
  simpa only [h.cross_zero,h.cross_right_zero,h.mixed vac,S.gXg_zero,mul_one] using eq

theorem Normal.core_quadratic (i j l m : M) :
    (∑ w, ∑ q, ∑ v, Z i j w q * J q v * Z w v l m) +
      (∑ a, S.cap R a i j * S.cup R a l m) = J j l * J i m := by
  have eq := R.pentagon_slots X X X X (ℓ 0) X X X X i j u l m u
  rw [S.sum_labels] at eq
  simp only [S.sum_xxx,S.sum_xxg,S.sum_xg,S.sum_gx] at eq
  change (∑ w, ∑ q, ∑ v, Z i j w q * J q v * Z w v l m) +
      (∑ a, S.cap R a i j * S.XgX R a 0 * S.cup R a l m) = J j l * J i m at eq
  simpa only [h.cross_zero,h.cross_right_zero,h.mixed vac,S.gXg_zero,mul_one] using eq

end CatLib.FusionMultiplicity.NearGroup
