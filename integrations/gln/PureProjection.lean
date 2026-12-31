/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:24:59 +08:00
-/
import integrations.gln.BraidPresentations
import Lean.Util.CollectAxioms

/-! # The pure quotient by the full twist is covered by the pure completion -/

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

theorem normal_embed (n : ℕ) : (embed n).toMonoidHom.range.Normal := by
  let : TopologicalSpace (Equiv.Perm (Fin n)) := ⊥
  let : DiscreteTopology (Equiv.Perm (Fin n)) := ⟨rfl⟩
  let ε := Hat.lift (endpointPerm n)
  have eq : (embed n).toMonoidHom.range = ε.toMonoidHom.ker := by
    ext g
    have h := completed_range _ (Pure n) le_rfl ε.toMonoidHom
      (fun W => (isClosed_discrete W).preimage ε.continuous) (Hat.lift_of _) g
    rw [Association.Pure,Subgroup.map_ker_self,Subgroup.mem_bot] at h
    exact h
  rw [eq]
  infer_instance

theorem pure_mem (x : completion (Pure (n+1))) :
    forget n (embed (n+1) x) ∈ Pencils.Pure n := by
  let q := forget n
  have := normal_Pur (sq n)
  have z : IsClosed (Pencils.Pure n : Set (ProfiniteBraidModFullTwist n)) :=
    Subgroup.isClosed_topologicalClosure _
  refine (incl_dense _).induction_on x (z.preimage (q.continuous.comp (embed (n+1)).continuous)) ?_
  intro g
  have a : Association.Pure (n+1) ≤ (Pencils.Pure n).comap (q.toMonoidHom.comp Hat.of) := by
    rw [Association.Pure,pure_eq]
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    change forget n (Hat.of (generator (n+1) i ^ 2)) ∈ Pencils.Pure n
    rw [← letter_rev i,map_pow,map_pow]
    rw [show forget n (Hat.of (letter (n+1) (n+1-2-i.val))) = _ from forget_letter _ (by omega)]
    exact sq_mem_Pur _ _
  have e : embed (n+1) (incl _ g) = Hat.of g.val := Hat.lift_of _ _
  rw [e]
  exact a g.property

def quotient (n : ℕ) : completion (Pure (n+1)) →ₜ* Pencils.Pure n :=
  ⟨((forget n).toMonoidHom.comp (embed (n+1)).toMonoidHom).codRestrict _
      (pure_mem (n := n)),((forget n).continuous.comp (embed (n+1)).continuous).subtype_mk _⟩

theorem onto (n : ℕ) : Surjective (quotient n) := by
  let D := (embed (n+1)).toMonoidHom.range
  have d : D.Normal := normal_embed _
  have s : Surjective (forget n) := (qq_surjective n).comp (comb_surjective n)
  let H := D.map (forget n).toMonoidHom
  have : H.Normal := d.map _ s
  have c : IsClosed (H : Set (ProfiniteBraidModFullTwist n)) :=
    ((isCompact_range (embed (n+1)).continuous).image (forget n).continuous).isClosed
  have e (i : ℕ) : sq n i ^ 2 ∈ H := by
    by_cases b : i < n
    · have h : i < n+1-1 := b
      let t : Association.Pure (n+1) := ⟨letter (n+1) i ^ 2,letter_square _ _⟩
      refine ⟨strands (n+1) i ^ 2,⟨incl _ t,?_⟩,?_⟩
      · exact (Hat.lift_of _ t).trans (map_pow Hat.of _ _)
      change forget n (strands _ i ^ 2) = _
      rw [map_pow,forget_letter i b]
    rw [ProfiniteBraidAction.sq,sb,sd,dite_eq_right b,map_one,map_one,one_pow]
    exact H.one_mem
  intro g
  obtain ⟨x,⟨t,rfl⟩,k⟩ := Pur_le_of_sq_mem (sq n) H c e g.property
  exact ⟨t,Subtype.ext k⟩

end CatLib.Frobenius.Gln.Bands
