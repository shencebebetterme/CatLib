/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:29:17 +08:00
-/
import integrations.gln.UniformCohomology
import integrations.gln.BraidLabels
import CatLib.FusionCategory.Frobenius.OrderedDiscreteness
import Lean.Util.CollectAxioms

/-! # The ordered action under arbitrary changes of marking -/

noncomputable section
namespace CatLib.Frobenius.Gln.Bands
open Function Set Filter Topology PadicSections PadicSections.GrothendieckTeichmullerTheory
open ArtinBraid BraidPadding External.Companion Growth Growth.Association
open PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
open PadicSections.GrothendieckTeichmullerTheory.K
open Braids Sphere Disk.Cuts
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 660000

variable {r n : ℕ} {m : ProfiniteInt₃} {f : F2}


theorem map_hat {G H : Type} [Group G] [Group H] (q : G →* H) (g : G) :
    Hat.map q (Hat.of g) = Hat.of (q g) := Hat.lift_of _ g

theorem embed_reorder (a : GroupOn n) (g : Hat (Pure n)) :
    embed n (Hat.map (reorderPure a) g) = Hat.of a * embed n g * (Hat.of a)⁻¹ := by
  refine hat_ext ((embed n).continuous.comp (Hat.map (reorderPure a)).continuous)
    ((continuous_const.mul (embed n).continuous).mul continuous_const) (fun x => ?_) g
  change embed n (Hat.map (reorderPure a) (Hat.of x)) = Hat.of a * embed n (Hat.of x) * _
  erw [map_hat,embed,map_hat,map_hat]
  change Hat.of (a * x.val * a⁻¹) = _
  rw [map_mul,map_mul,map_inv]
  rfl

theorem project_reorder (r : ℕ) (a : GroupOn n) (g : Hat (Pure n)) :
    Association.project r n (Hat.map (reorderPure a) g) =
      Hat.map (reorder r a) (Association.project r n g) := by
  refine hat_ext ((Association.project r n).continuous.comp (Hat.map (reorderPure a)).continuous)
    ((Hat.map (reorder r a)).continuous.comp (Association.project r n).continuous) (fun x => ?_) g
  have w (y : Pure n) : Association.project r n (Hat.of y) =
      Hat.of (projection r _ y) := project_incl r n y
  change Association.project r n (Hat.map (reorderPure a) (Hat.of x)) =
    Hat.map (reorder r a) (Association.project r n (Hat.of x))
  rw [map_hat,w,w,map_hat]
  rfl

variable {v : Hat (Pure n) ≃ₜ* Hat (Pure n)}

theorem pure_reorders (h : IsGrothendieckTeichmullerPair m f)
    (t : Restricts m f (Pure n) v) (a : GroupOn n) :
    ∃ z : Hat (Pure n), ∀ g, z * v (Hat.map (reorderPure a) g) =
      Hat.map (reorderPure a) (v g) * z := by
  obtain ⟨u,d,k⟩ := t
  obtain ⟨w,ε,_,s,c,b,perm,_⟩ := permutation_action n h
  have e : ε (Hat.of a * (u (Hat.of a))⁻¹) = 1 := by
    rw [map_mul,map_inv,d.unique s,perm,mul_inv_cancel]
  obtain ⟨z,t⟩ := (completed_range _ (Pure n) le_rfl ε c b _).mpr
    (by rw [e]; exact Subgroup.one_mem _)
  have l (g) : embed n (v g) = u (embed n g) := k g
  have q : embed n z = Hat.of a * (u (Hat.of a))⁻¹ := t
  refine ⟨z,fun g => faithful n ?_⟩
  erw [map_mul,map_mul,q,l,embed_reorder,embed_reorder,l,map_mul,map_mul,map_inv]
  group

set_option maxHeartbeats 120000 in
theorem natural_reorders (h : IsGrothendieckTeichmullerPair m f)
    (bm : ∃ b, m = b^r) {σ : GroupOf r n →ₜ* GroupOf r n}
    (s : Association.Act (ordered r n) f σ) : NaturalReorders σ := by
  obtain ⟨π,_,t,v,b,d⟩ := lift_action h n bm
  rw [ordered_unique s t]
  intro a
  obtain ⟨z,e⟩ := pure_reorders h b a
  let R : GroupOf r n →ₜ* GroupOf r n := Hat.map (reorder r a)
  let A : completion (Pure n) →ₜ* completion (Pure n) := Hat.map (reorderPure a)
  let q := Association.project r n
  have c (y) : R (q y) = q (A y) := (project_reorder r a y).symm
  let x : completion (Pure n) := z
  refine ⟨R,q x,fun x => map_hat (reorder r a) x,fun g => ?_⟩
  obtain ⟨y,rfl⟩ := project_onto r n g
  change q x * π (R (q y)) = R (π (q y)) * q x
  have eq (x) : π (q x) = q (v x) := d x
  rw [c,eq,eq,c,← map_mul,← map_mul]
  have eq' : x * v (A y) = A (v y) * x := e y
  exact congrArg q eq'

/-- The weight test uses a choice compatible with every reordering,
including braids outside the ordered group. -/
theorem weighted_faces (r n : ℕ) (hr : 0 < r) (hn : 0 < n) : WeightedFaces r n := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨D,d⟩ := chart r n
    refine ⟨D,?_⟩
    intro ℓ i κ p hp ne U o a
    obtain ⟨m,f,u,bm,b,s,e⟩ := Tripod.near_tested (κ := κ) hp ne o a r hr
    obtain ⟨σ,onto,c,w⟩ := d u bm
    exact ⟨f,b,σ,⟨ordered_coherent _ _ (Tripod.five u),reversal u,s.word hp ne hr bm,
      onto,c,(act m f).toMonoidHom,u.bij.2,w,e⟩,natural_reorders u bm c⟩

open Lean in
run_cmd do
  for name in [``embed_reorder, ``project_reorder, ``pure_reorders,
      ``natural_reorders, ``weighted_faces] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Bands
