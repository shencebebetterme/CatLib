/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 04:35:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.NormalProduct
public import CatLib.FusionCategory.Frobenius.FanModel
public import CatLib.FusionCategory.Frobenius.PrimeMotion

/-! # The pure braid group as a product of point motions

One ordinary point can be omitted. To shorten any nontrivial interval,
move an endpoint different from the omitted point.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open Module ArtinBraid Sphere ColoredBraid OrderedCover Constituent RankOneUpdate Motion
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {I : Type*} {n : ℕ} {w : Fin n → I} {V : Type} [AddCommGroup V] [Module ℂ V]
local notation "F" => Fin (n+1)

namespace Motion

abbrev Marks (n k : ℕ) :=
  {a : Fin (n+1) × Fin (n+1) // a.2.val = a.1.val+1 ∧ a.1.val ≠ k}

theorem generate_except (w : Fin n → I) (k : ℕ) :
    (⨆ a : Marks n k, moving w a.val.1 a.val.2) = ⊤ := by
  let N := ⨆ a : Marks n k, moving w a.val.1 a.val.2
  have mem (x y : F) (e : y.val = x.val+1) (ne : x.val ≠ k) (t : F) : step w x y t ∈ N :=
    (le_iSup (fun a : Marks n k => moving w a.val.1 a.val.2) ⟨(x,y),e,ne⟩) (member w t)
  apply top_unique
  apply generated
  intro x y xy
  change chord w x y ∈ N
  induction d : y.val - x.val using Nat.strong_induction_on generalizing x y with
  | h d ih =>
    by_cases short : y.val = x.val+1
    · have e : chord w x y = 1 := by
        apply Subtype.ext
        rw [val w xy.le]
        apply Subtype.ext
        rw [Hexagon.loop_val (Fin.le_def.mp xy.le) (Nat.le_of_lt_succ y.isLt),
          show y.val-x.val = 1 by omega,Disk.Intervals.twist_one]
        rfl
      rw [e]
      exact N.one_mem
    by_cases left : x.val ≠ k
    · let z : F := ⟨x.val+1,by omega⟩
      have e : z.val = x.val+1 := rfl
      have t := mem x z e left y
      rw [step,swap w y x,swap w y z] at t
      simpa only [inv_mul_cancel_right] using N.mul_mem t (ih _ (by omega) z y (by omega) rfl)
    let z : F := ⟨y.val-1,by omega⟩
    have e : y.val = z.val+1 := by dsimp [z]; omega
    have t := mem z y e (by omega) x
    rw [step] at t
    simpa only [mul_inv_rev,inv_inv,inv_mul_cancel_right] using
      N.mul_mem (N.inv_mem t) (ih _ (by omega) x z (by omega) rfl)

end Motion

variable [FiniteDimensional ℂ V] (ρ : Representation ℂ (stabilizer w) V)

theorem integralModel_of_motions (irr : ρ.IsIrreducible) (k : ℕ)
    (test : ∀ p q : F, q.val = p.val+1 → p.val ≠ k →
      IntegralCharacter ((ordered ρ).comp (moving w p q).subtype)) : IntegralModel ρ := by
  have ss := Boundary.normal_restriction ρ (Pure w) (inferInstance : ρ.IsSemisimpleRepresentation)
  have fg (p q : F) : Group.FG (moving w p q) := (Group.fg_iff_subgroup_fg _).mpr
    ((Subgroup.fg_iff _).mpr ⟨_,rfl,Set.finite_range (step w p q)⟩)
  obtain ⟨L,fin,full,stable⟩ := stableSpan_of_normal_product (ordered ρ) ss _
    (fun a : Marks n k => normal w (gap_next a.property.1)) (fun _ => fg _ _)
    (generate_except w k) (fun a => test _ _ a.property.1 a.property.2)
  exact integralModel_of_stableSpan irr (stableSpan_of_kernel ρ (perm w) L fin full
    (fun g hg => stable ⟨g,hg⟩))

/-- All dimensions and colorings. Rigidity is unnecessary. -/
theorem integralModel_reflections (irr : ρ.IsIrreducible)
    (quasi : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (rank : IntervalReflections ρ) : IntegralModel ρ := by
  apply integralModel_of_motions ρ irr 0
  intro p q e _
  exact moving_character ρ (gap_next e) quasi (fun t =>
    ⟨rank _ (chord_interval p t),rank _ (chord_interval q t)⟩)

end CatLib.Frobenius.External
