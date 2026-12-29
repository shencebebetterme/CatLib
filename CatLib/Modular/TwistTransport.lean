/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:37:41 +08:00
-/
module

public import CatLib.Modular.PositiveTwist
public import CatLib.TensorCategory.RibbonEquivalence

/-! # Transporting simple twist eigenvalues along ribbon equivalences -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] [IsAlgClosed k] {C D : Type*}
    [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
    [BraidedCategory C] [BraidedCategory D]

/-- A linear equivalence that preserves twists preserves their simple eigenvalues. -/
theorem twistScalar_map_equivalence (r : RibbonStructure C) (s : RibbonStructure D)
    (E : C ≌ D) [E.functor.Linear k] (h : TensorCategory.PreservesTwist E.functor r.θ s.θ)
    (i : SimpleClass C) :
    twistScalar k s (SimpleClass.mapEquivalence E.functor i) = twistScalar k r i := by
  let := BraidedFusionCategory.ofExisting k D
  apply twistScalar_of_iso s _ (SimpleClass.mapRepIso E.functor _)
  rw [← h, ← twistScalar_smul_id k r, Functor.map_smul]
  exact congrArg (twistScalar k r i • ·) (E.functor.map_id i.rep)

end CatLib.FusionCenter
