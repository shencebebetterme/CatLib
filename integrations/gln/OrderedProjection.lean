/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:25:54 +08:00
-/
import integrations.gln.PureProjection
import Lean.Util.CollectAxioms

/-! # Factoring the ordered sphere quotient through the pencil target -/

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

def full (n : ℕ) : Association.Pure (n+1) :=
  ⟨_,(OuterTwist.full (n+1)).disk.pure⟩

theorem full_image (n : ℕ) : comb n (embed (n+1) (incl _ (full n))) = om (sb n) (n+1) := by
  have d : embed (n+1) (incl _ (full n)) = Hat.of (fullTwist (n+1)) := Hat.lift_of _ _
  rw [d,full_word,← hat_of_om_sd]
  have e := Braids.map_om (reverse n) (s := letter (n+1)) (t := sd n) reverse_letter (n+1) le_rfl
  exact (Hat.lift_of _ _).trans (congrArg Hat.of e)

theorem kernel (r n : ℕ) :
    (quotient n).toMonoidHom.ker ≤ (Association.project r (n+1)).toMonoidHom.ker := by
  intro x hx
  have b := congrArg Subtype.val (show quotient n x = 1 from hx)
  obtain ⟨z,e⟩ := ((kerOf_holds w1_holds₂ n).2.1 (comb n (embed (n+1) x))).mp b
  have d : zp (incl _ (full n)) z = x := by
    apply faithful
    apply comb_injective
    rw [map_profinitePow,map_profinitePow,full_image]
    exact e
  have c : projection r _ (full n) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (kill_outer r _ _ (.full _))
  change Association.project r (n+1) x = 1
  rw [← d,map_profinitePow,project_incl,c,map_one,one_profinitePow]

theorem factor (r n : ℕ) :
    ∃ q : Pencils.Pure n →ₜ* completion (Ordered r (n+1)),
      Surjective q ∧ ∀ x, q (quotient n x) = Association.project r (n+1) x := by
  let q := MonoidHom.liftOfSurjective _ (show Surjective (quotient n).toMonoidHom from onto n)
    ⟨_,kernel r n⟩
  have a (x) : q (quotient n x) = Association.project r (n+1) x :=
    MonoidHom.liftOfRightInverse_comp_apply ..
  have c : Continuous q := by
    apply ((quotient n).continuous.isClosedMap.isQuotientMap (quotient n).continuous
      (onto n)).continuous_iff.mpr
    change Continuous (q ∘ quotient n)
    rw [show q ∘ quotient n = ⇑(Association.project r (n+1)) from funext a]
    exact (Association.project r (n+1)).continuous
  refine ⟨⟨q,c⟩,?_,a⟩
  intro t
  obtain ⟨x,rfl⟩ := project_onto r (n+1) t
  exact ⟨_,a x⟩

end CatLib.Frobenius.Gln.Bands
