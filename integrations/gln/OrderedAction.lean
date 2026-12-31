/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:21:00 +08:00
-/
import integrations.gln.PureIntervals
import integrations.gln.SmallTeichmuller
import Lean.Util.CollectAxioms

/-! # One Frobenius on all interval twists in the sphere quotient -/

noncomputable section
namespace CatLib.Frobenius.Gln.Bands
open Function Set Filter Topology PadicSections PadicSections.GrothendieckTeichmullerTheory
open ArtinBraid BraidPadding External.Companion Growth Growth.Association
open PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
open PadicSections.GrothendieckTeichmullerTheory.K
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 320000

variable {n : ℕ}

variable {m : ProfiniteInt₃} {f : F2}

open Disk.Intervals Braids Sphere
variable {r : ℕ}

theorem cover (u : IsGrothendieckTeichmullerPair m f) (n : ℕ) :
    ∃ v : completion (Pure n) ≃ₜ* completion (Pure n), Restricts m f (Pure n) v ∧
      ∀ x : Pure n, DiskTwist x.val →
        ∃ b, v (incl _ x) = b * lp (incl _ x) m * b⁻¹ :=
  on_cover (Pure n) le_rfl u

variable {v : completion (Pure n) ≃ₜ* completion (Pure n)}

def projected (r : ℕ) (v : completion (Pure n) ≃ₜ* completion (Pure n)) :
    Pure n →* completion (Ordered r n) :=
  (Association.project r n).toMonoidHom.comp (v.toMulEquiv.toMonoidHom.comp (incl _))

theorem descend (r : ℕ) (bm : ∃ b, m = b^r)
    (z : ∀ x : Pure n, DiskTwist x.val → ∃ b, v (incl _ x) = b * lp (incl _ x) m * b⁻¹) :
    ∃ σ : completion (Ordered r n) →ₜ* completion (Ordered r n),
      ∀ x : completion (Pure n), σ (Association.project r n x) = Association.project r n (v x) := by
  have e : Sphere.relations r (Pure n) ≤ (projected r v).ker := by
    have k (x : Pure n) (hx : DiskTwist x.val) : ∃ b : completion (Ordered r n),
        projected r v x = b * incl _ (projection r _ x) * b⁻¹ := by
      have d : incl _ (projection r _ x) ^ r = 1 := by rw [← map_pow,projection_period _ _ _ hx,map_one]
      obtain ⟨b,w⟩ := z x hx
      refine ⟨Association.project r n b,?_⟩
      change Association.project r n (v (incl _ x)) = _
      rw [w,map_mul,map_mul,map_inv,lp_map,project_incl,Tripod.fixes_torsion bm d]
    refine lift_condition _ _ _ (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨b,w⟩ := k x hx
      rw [map_pow,w,conj_pow,← map_pow,projection_period _ _ _ hx,map_one,mul_one,mul_inv_cancel]
    have d : projection r _ x = 1 := (QuotientGroup.eq_one_iff _).mpr (kill_outer r _ x hx)
    obtain ⟨b,w⟩ := k x hx.disk
    rw [w,d,map_one,mul_one,mul_inv_cancel]
  let b := QuotientGroup.lift _ _ e
  obtain ⟨σ,t⟩ := extend_compact b
  refine ⟨σ,?_⟩
  intro x
  refine (incl_dense _).induction_on x (isClosed_eq
    (σ.continuous.comp (Association.project r n).continuous) ((Association.project r n).continuous.comp v.continuous)) ?_
  intro g
  rw [project_incl,t]
  rfl

theorem lift_action (u : IsGrothendieckTeichmullerPair m f) (n : ℕ)
    (bm : ∃ b, m = b^r) :
    ∃ σ : completion (Ordered r n) →ₜ* completion (Ordered r n),
      Surjective σ ∧ Act (ordered r n) f σ ∧
      ∃ v : completion (Pure n) ≃ₜ* completion (Pure n), Restricts m f (Pure n) v ∧
        ∀ x : completion (Pure n), σ (Association.project r n x) = Association.project r n (v x) := by
  obtain ⟨v,t,z⟩ := cover u n
  obtain ⟨σ,e⟩ := descend r bm z
  refine ⟨σ,?_,?_,v,t,e⟩
  · intro x
    obtain ⟨y,rfl⟩ := project_onto r n x
    exact ⟨Association.project r n (v.symm y),by rw [e,v.apply_symm_apply]⟩
  intro i j ij jn
  have a : Maps (Association.project r n) (pureLine n) (ordered r n) := fun _ _ => rfl
  have k := congrArg (Association.project r n) (pure_act u t i j ij jn)
  erw [map_mul,map_mul,← e,lp_map,a.regroup,a i j,Tripod.fixes_torsion bm (ordered_period r n i j)] at k
  exact k

open Lean in
run_cmd do
  for name in [``acts, ``pure_coherent, ``ordered_coherent,
      ``pure_act, ``lift_action] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Bands
