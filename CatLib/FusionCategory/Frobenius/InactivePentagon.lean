/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 09:13:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FoldedPrimitives

/-! # The pentagon equations for a simple constituent with an inactive diagonal -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Five
open Hodge Sphere Boundary groupCohomology Module Constituent AffineImage
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (S : FourForms V r) (ρ : Representation ℂ (Ordered r 5) V) (ss : EdgeSemisimple ρ chart)

theorem inactive (hr : 0 < r) (semi : ρ.IsSemisimpleRepresentation)
    (U : Subrepresentation ρ) (atom : IsAtom U)
    (miss : ∃ d, Hodge.diagonal d ∧ U.toRepresentation (chart.loopAt r d) = 1)
    (b : cocycles₁ (Rep.of ρ)) (mem : ∀ g, b g ∈ U) :
    ∃ u, Primitives S ρ chart ss b u := by
  let C := Rep.of U.toRepresentation
  let : FiniteDimensional ℂ C := inferInstanceAs (FiniteDimensional ℂ U.toSubmodule)
  have irr : C.ρ.IsIrreducible := irreducible_of_atom atom
  let d : cocycles₁ C := ⟨fun g => ⟨b g,mem g⟩,(mem_cocycles₁_iff _).mpr fun g h =>
    Subtype.ext ((mem_cocycles₁_iff b).mp b.2 g h)⟩
  by_cases van : H1π C d = 0
  · obtain ⟨v,hv⟩ := (H1π_eq_zero_iff d).mp van
    exact primitives_of_common S ρ chart ss b v.val fun x _ =>
      congrArg Subtype.val (congrFun hv (chart.loopAt r x))
  obtain ⟨p,ret,nat⟩ := split semi U
  have a : Factors ρ b (send d) (U.toSubmodule.subtype.comp p) := by
    constructor
    · intro g h e v
      have u : C.ρ g (p v) = C.ρ h (p v) :=
        congrArg (fun m => linear d m (p v)) e
      exact congrArg Subtype.val ((nat g v).trans u)
    intro g h e
    have u := congrArg (fun m => motion d m 0) e
    rw [send_apply,send_apply,map_zero,map_zero,zero_sub,zero_sub,neg_inj] at u
    exact congrArg Subtype.val ((ret (d g)).trans u)
  exact a.solve S ss hr (fold_cocycle hr irr d van miss)

end CatLib.Frobenius.External.Five
