/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 00:07:04 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.Associator
public import CatLib.TensorCategory.Recoupling.Pentagon

/-! # Changing trivalent bases in a CatLib recoupling model -/

@[expose] public section
namespace CatLib.FusionChannels.Recoupling

variable {I k : Type} [Fintype I] [DecidableEq I] [Field k] {N : FusionChannels I}

/-- The pentagon of an orthogonal recoupling system on its admissible channels. -/
theorem satisfiesPentagon (A : N.Recoupling k) :
    CatLib.Recoupling.SatisfiesPentagon (fun a b c => (N.allows a b c).toNat) A.F :=
  fun a b c d e x p z t _ _ _ _ _ _ => (A.pentagon a b c d e x p z t).symm

/-- Rescaling each trivalent basis by a unit preserves the scalar pentagon. -/
theorem pentagon_gauge (A : N.Recoupling k) (u : I → I → I → kˣ) :
    CatLib.Recoupling.SatisfiesPentagon (fun a b c => (N.allows a b c).toNat)
      (CatLib.Recoupling.gaugeTransform u A.F) :=
  (CatLib.Recoupling.gaugeTransform_iff _ u _).2 A.satisfiesPentagon

end CatLib.FusionChannels.Recoupling
