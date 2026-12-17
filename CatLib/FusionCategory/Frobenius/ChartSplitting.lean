/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 08:44:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ChartDetection
public import CatLib.FusionCategory.Frobenius.DetectedLifting
public import CatLib.FusionCategory.Frobenius.TensorDescent
import Mathlib.Tactic.FinCases

/-! # Semisimplicity on the full chart from three curves -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open Sphere Boundary Constituent Disk.Slots
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {G J V : Type} [Group G] {H : J → Type} [∀ j, Group (H j)]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

namespace Boundary

theorem semisimple_of_joint (f : ∀ j, H j →* G)
    (joint : ∀ (B : Rep.{0} ℂ G) [FiniteDimensional ℂ B], B.ρ.IsSemisimpleRepresentation → JointOn f B)
    (ρ : Representation ℂ G V) (ss : ∀ j, Representation.IsSemisimpleRepresentation (ρ.comp (f j))) :
    ρ.IsSemisimpleRepresentation := by
  let D := Set.range fun j => (f j).range
  have det : Constituent.Detects D := by
    intro B _ t b hb
    apply joint B t b
    intro j
    obtain ⟨v,h⟩ := hb (f j).range ⟨j,rfl⟩
    exact ⟨v,fun x => h ((f j).rangeRestrict x)⟩
  apply semisimple_of_adjoint
  apply det.fixedLift
  rintro _ ⟨j,rfl⟩
  let σ : Representation ℂ (H j) V := ρ.comp (f j)
  let τ : Representation ℂ (f j).range V := ρ.comp (f j).range.subtype
  have same : Set.range σ = Set.range τ := by
    ext x
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨(f j).rangeRestrict g,rfl⟩
    rintro ⟨⟨_,⟨g,rfl⟩⟩,rfl⟩
    exact ⟨g,rfl⟩
  have t := (RepresentationTheory.semisimple_iff_of_span_eq σ τ (by rw [same])).mp (ss j)
  let e := (Representation.Equiv.dualTensorHom τ τ).symm
  apply fixedLift_of_semisimple
  change (τ.linHom τ).IsSemisimpleRepresentation
  refine by_embedding _ _ e.toLinearEquiv.toLinearMap e.toLinearEquiv.injective ?_
    (tensor_semisimple (dual_semisimple t) t)
  intro g x
  exact DFunLike.congr_fun (e.isIntertwining' g) x

end Boundary

namespace Hodge.Packets
open External Polygon
variable {n r : ℕ} (p : Packets n)

theorem chart_semisimple (hr : 0 < r) (five : FiveChamber r)
    (ρ : Representation ℂ (Ordered r n) V) (ss : EdgeSemisimple ρ p) :
    Representation.IsSemisimpleRepresentation (ρ.comp (p.group r).subtype) := by
  apply semisimple_of_joint (p.three r) (fun B _ => p.three_joint hr five B)
  intro j
  fin_cases j
  · exact ss side0
  · exact ss side1
  exact ss side3

end Hodge.Packets
end CatLib.Frobenius
