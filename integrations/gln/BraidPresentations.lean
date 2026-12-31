/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:24:13 +08:00
-/
import integrations.gln.OrderedAction
import integrations.gln.PencilSplitting
import AnabelianGeometry.GrothendieckTeichmuller.GroupTheory.BraidRelations.Kernel
import Lean.Util.CollectAxioms

/-! # Comparing the two completed presentations of the braid group -/

noncomputable section
namespace CatLib.Frobenius.Gln.Bands
open Function Set Filter Topology PadicSections PadicSections.GrothendieckTeichmullerTheory
open ArtinBraid BraidPadding External.Companion Growth Growth.Association
open PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
open PadicSections.GrothendieckTeichmullerTheory.K
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {n : ℕ}

variable {m : ProfiniteInt₃} {f : F2}

open Braids Sphere
variable {r : ℕ}

theorem presentBr (n : ℕ) : ∃ v : Br n →* GroupOn (n+1),
    ∀ i < n, v (sd n i) = letter (n+1) i := by
  let l := fun i : Fin n => letter (n+1) i.val
  have t : SatisfiesBraidRelations n (letter (n+1)) := Braids.letters (n := n+1) (MonoidHom.id _)
  have d : ∀ r ∈ artinBraidRelations n, FreeGroup.lift l r = 1 := by
    rintro _ ⟨i,j,⟨h,rfl⟩|⟨h,rfl⟩⟩ <;>
      simp only [map_mul,map_inv,mul_inv_eq_one,FreeGroup.lift_apply_of,l]
    · rw [← h]
      exact t.1 i.val (by omega)
    exact (t.2 i.val j.val h j.isLt).eq
  refine ⟨PresentedGroup.toGroup d,fun i h => ?_⟩
  rw [sd,dite_eq_left h,PresentedGroup.toGroup.of]

def reverse (n : ℕ) : GroupOn (n+1) →* Br n :=
  (present (n := n+1) (sd n) (BT_sd n)).choose

theorem reverse_letter (i : ℕ) (h : i < n) : reverse n (letter (n+1) i) = sd n i :=
  (present (n := n+1) (sd n) (BT_sd n)).choose_spec i h

def restore (n : ℕ) : Br n →* GroupOn (n+1) := (presentBr n).choose

theorem restore_sd (i : ℕ) (h : i < n) : restore n (sd n i) = letter (n+1) i :=
  (presentBr n).choose_spec i h

theorem reverse_restore (x : Br n) : reverse n (restore n x) = x := by
  suffices (reverse n).comp (restore n) = MonoidHom.id _ from DFunLike.congr_fun this x
  apply PresentedGroup.ext
  intro i
  have e : sd n i.val = PresentedGroup.of i := by rw [sd,dite_eq_left i.isLt]
  change reverse n (restore n (PresentedGroup.of i)) = PresentedGroup.of i
  rw [← e,restore_sd _ i.isLt,reverse_letter _ i.isLt]

theorem restore_reverse (x : GroupOn (n+1)) : restore n (reverse n x) = x := by
  suffices (restore n).comp (reverse n) = MonoidHom.id _ from DFunLike.congr_fun this x
  apply PresentedGroup.ext
  intro i
  change restore n (reverse n (generator (n+1) i)) = generator (n+1) i
  rw [← letter_rev i,reverse_letter _ (by omega),restore_sd _ (by omega)]

def comb (n : ℕ) : Whole (n+1) →ₜ* Hat (Br n) := Hat.map (reverse n)

theorem comb_letter (i : ℕ) (h : i < n) : comb n (strands (n+1) i) = sb n i :=
  (Hat.lift_of _ (letter (n+1) i)).trans (congrArg Hat.of (reverse_letter _ h))

theorem comb_surjective (n : ℕ) : Surjective (comb n) := by
  intro x
  refine hat_ind (isCompact_range (comb n).continuous).isClosed ?_ x
  intro g
  exact ⟨Hat.of (restore n g),(Hat.lift_of _ _).trans (congrArg Hat.of (reverse_restore _))⟩

theorem comb_injective (n : ℕ) : Injective (comb n) := by
  refine LeftInverse.injective (g := Hat.map (restore n)) ?_
  intro x
  refine hat_ext (u := fun z => Hat.map (restore n) (comb n z))
    ((Hat.map (restore n)).continuous.comp (comb n).continuous) continuous_id ?_ x
  intro g
  rw [show comb n (Hat.of g) = Hat.of (reverse n g) from Hat.lift_of _ _]
  exact (Hat.lift_of _ _).trans (congrArg Hat.of (restore_reverse _))

def forget (n : ℕ) := (qq n).comp (comb n)

theorem forget_letter (i : ℕ) (h : i < n) : forget n (strands (n+1) i) = sq n i := by
  change qq n (comb n (strands (n+1) i)) = _
  rw [comb_letter _ h]
  rfl

end CatLib.Frobenius.Gln.Bands
