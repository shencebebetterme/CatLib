/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:39:22 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitValuations

/-! # Finite Galois subcovers of a marked tower -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
open Function Set Arrangement MvPolynomial IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000

variable {k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W U : ValuationSubring N} {ρ : G →* RingAut N}
    {x t y u r : N} {m : ℕ}

variable {P : ProfiniteGrp.{0}} {p : ℕ} {π : Γ k x →* P}
  {H C : OpenNormalSubgroup P}

def cut (π : Γ k x →* P) (C : OpenNormalSubgroup P) :
    Γ k x →* P ⧸ C.toSubgroup :=
  (QuotientGroup.mk' _).comp π

theorem cut_eq (g : Γ k x) : cut π C g = 1 ↔ π g ∈ C :=
  QuotientGroup.eq_one_iff _

theorem cut_cont (a : Tower p π) (C : OpenNormalSubgroup P) : Continuous (cut π C) :=
  QuotientGroup.continuous_mk.comp a.continuous

abbrev Slice (π : Γ k x →* P) (C : OpenNormalSubgroup P) :=
  Subcover k (action (Base k x)) (cut π C)

theorem slice (π : Γ k x →* P) (C : OpenNormalSubgroup P) : Nonempty (Slice π C) :=
  subcover (fun a g => fixes_scalar g a) _

namespace Slice

variable (D : Slice π C)

def X : D.L := ⟨x,D.invariant (fun g => fixes_x g)⟩

theorem val_X : D.i D.X = x := rfl

theorem action_eq (g : Γ k x) (z : D.L) : D.i (D.τ (D.π g) z) = g (D.i z) := D.action _ _

theorem lift_ker {g : Γ k x} (h : π g ∈ C) : D.π g = 1 := by
  apply Subtype.ext
  apply RingEquiv.ext
  intro z
  apply D.i.injective
  exact (D.move g z).trans ((D.mem _).mp z.2 g ((cut_eq g).mpr h))

theorem finite : Finite D.act.range := by
  have le : (cut π C).rangeRestrict.ker ≤ D.π.ker := by
    intro g h
    exact D.lift_ker ((cut_eq g).mp (congrArg Subtype.val (show (cut π C).rangeRestrict g = 1 from h)))
  let f := (cut π C).rangeRestrict.liftOfSurjective (cut π C).rangeRestrict_surjective ⟨D.π,le⟩
  apply Finite.of_surjective f
  intro g
  obtain ⟨a,rfl⟩ := D.act.rangeRestrict_surjective g
  exact ⟨(cut π C).rangeRestrict a,by simp [f]; rfl⟩

theorem pow (s : Stage p N H C m) (g : D.act.range) : g ^ m = 1 := by
  obtain ⟨a,rfl⟩ := D.act.rangeRestrict_surjective g
  change D.π a ^ m = 1
  rw [← map_pow]
  exact D.lift_ker (by rw [map_pow]; exact s.pow _)

theorem at_gauss (g : Gauss V W (pt x)) : Gauss V (W.comap D.i) (pt D.X) :=
  D.gauss (fun _ => rfl) g

theorem trans (tr : Transcendental k x) : Transcendental k D.X :=
  (D.independent (v := pt D.X) (fun _ => rfl) (ind tr)).transcendental ()

variable [IsGalois (Base k x) N]

theorem detects (a : Tower p π) (g : Γ k x) : D.π g = 1 ↔ π g ∈ C := by
  refine ⟨fun h => ?_,D.lift_ker⟩
  let B := (cut π C).ker
  have cl : IsClosed (B : Set (Γ k x)) := isClosed_eq (cut_cont a C) continuous_const
  let T : ClosedSubgroup (Γ k x) := ⟨B,cl⟩
  apply (cut_eq g).mp
  change g ∈ T.toSubgroup
  rw [← InfiniteGalois.fixingSubgroup_fixedField T,IntermediateField.mem_fixingSubgroup_iff]
  intro z m
  let u : D.L := ⟨z,(D.mem z).mpr ((IntermediateField.mem_fixedField_iff B z).mp m)⟩
  change g (D.i u) = D.i u
  rw [← D.action_eq,h,map_one,RingAut.one_apply]

theorem gal : Over D.τ (Base k D.X) := by
  have gal : Over (action (Base k x)) (fixedField k (pt x)) := by
    refine ⟨fun g h e => AlgEquiv.ext fun u => RingEquiv.congr_fun e u,
      fun z => ⟨fun hz => ?_,fun hz => fixes hz⟩⟩
    let B : IntermediateField (Base k x) N := ⊥
    have u : z ∈ B := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup B,IntermediateField.mem_fixedField_iff]
      exact fun g _ => hz g
    obtain ⟨b,rfl⟩ := IntermediateField.mem_bot.mp u
    exact b.2
  exact D.galois gal (fun _ => rfl)

end Slice

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
