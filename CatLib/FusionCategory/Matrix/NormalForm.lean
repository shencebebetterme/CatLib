/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:44:33 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.NormalForm
public import CatLib.FusionCategory.Matrix.Fusion

/-! # Normal forms of coherent matrix models

The generating basis of a rigid matrix realization already has the
prescribed associator. Its parameter is retained literally in the
corresponding normal form.
-/

@[expose] public section
noncomputable section
namespace FusionMat.Coherent
open CategoryTheory CatLib
set_option backward.isDefEq.respectTransparency false

variable {k S I : Type*} [Field k] [Fintype S] [DecidableEq S]
    {N : S → S → S → Prop} [∀ a b c, Decidable (N a b c)] {e : S}
    (family : I → S → S → S → S → S → S → k) (z : I)
    {G : S → S → S → S → S → S → k} (h : Coherent N (family z) G e)
    (r : letI := monoidalCategory N (family z) G e h
         Nonempty (RigidCategory (Obj k S)))

/-- Use the prescribed member of a family as a normal form on its matrix category. -/
def normalForm :
    letI := h.fusion r
    FSymbol.NormalForm k N e family (Obj k S) :=
  letI := h.fusion r
  ⟨realization h, Iso.refl _, realization_isUnital h, realization_generates h, z,
    realization_fSymbol h⟩

@[simp] theorem normalForm_parameter :
    letI := h.fusion r
    (normalForm family z h r).parameter = z := rfl

end FusionMat.Coherent
