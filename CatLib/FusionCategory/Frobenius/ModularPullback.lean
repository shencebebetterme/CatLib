/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:40:16 +08:00
-/
module

public import CatLib.FusionCategory.NondegenerateImage
public import CatLib.FusionCategory.LocalModuleTrace
public import CatLib.TensorCategory.Ribbon.BraidedTrace
public import CatLib.TensorCategory.Ribbon.Pullback
public import CatLib.Modular.NondegenerateSMatrix

/-! # Transporting a modular ribbon and its scalar trace

Transparency is tested after the equivalence. This avoids making
compatible choices of label sets for the two S-matrices.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable (k : Type) [Field k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] [BraidedCategory C] [BraidedCategory D]
    (e : C ≌ D) [e.functor.Braided] [e.functor.Additive]
    [e.functor.Linear k] (r : RibbonStructure D)

omit [e.functor.Additive] in
theorem trace_pullback {X : C} (f : X ⟶ X) :
    ribbonTrace k (r.pullback e.functor) X f =
      ribbonTrace k r (e.functor.obj X) (e.functor.map f) := by
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit k
  apply smul_left_injective k (id_nonzero (𝟙_ D))
  have h := (r.pullback e.functor).trace_braided r e.functor f (r.map_pullback _ _)
  rw [ribbonTrace_asHom k, ribbonTrace_asHom k, Functor.map_smul, e.functor.map_id,
    Linear.smul_comp, Category.id_comp, Linear.comp_smul, Functor.Monoidal.ε_η] at h
  exact h.symm

omit [e.functor.Additive] in
/-- Pullback dimensions for any chosen representatives related by the functor. -/
theorem dimension_pullback_of_iso {X : C} {Y : D} (f : e.functor.obj X ≅ Y) :
    pivotalDimension k (r.pullback e.functor).toBraidingTwist.toPivotal X =
      pivotalDimension k r.toBraidingTwist.toPivotal Y := by
  rw [← ribbonTrace_id_eq_pivotalDimension, trace_pullback, e.functor.map_id,
    ribbonTrace_id_eq_pivotalDimension]
  exact congrArg (TensorCategory.unitEndEquiv (k := k) (C := D)).symm
    (pivotalDimension_iso _ f)

omit [e.functor.Additive] in
theorem dimension_pullback (X : D) :
    pivotalDimension k (r.pullback e.functor).toBraidingTwist.toPivotal (e.inverse.obj X) =
      pivotalDimension k r.toBraidingTwist.toPivotal X :=
  dimension_pullback_of_iso k e r (e.counitIso.app X)

include e in
omit [e.functor.Linear k] in
theorem nondegenerate_pullback (h : IsMugerNondegenerate D) : IsMugerNondegenerate C := by
  funext X
  apply propext
  rw [← isSumOfTensorUnits_map_iff e.functor e.fullyFaithfulFunctor X, ← h]
  constructor
  · intro a Y _
    exact ((centralizes_map_iff e.functor X (e.inverse.obj Y)).mpr
      (a _ trivial)).of_mono_right (e.counitIso.app Y).inv
  · intro a Y _
    exact (centralizes_map_iff e.functor X Y).mp (a _ trivial)

omit [e.functor.Linear k] in
theorem modular_pullback [IsAlgClosed k] [CharZero k] (h : IsMugerNondegenerate D) :
    (r.pullback e.functor).IsModular k := by
  let := BraidedFusionCategory.ofExisting k C
  exact (r.pullback e.functor).isModular_of_isMugerNondegenerate k
    (nondegenerate_pullback k e h)

end CatLib.Frobenius
