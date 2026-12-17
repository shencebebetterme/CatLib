/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 16:07:16 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.FiniteLengthTrace
public import CatLib.TensorCategory.ExactQuantumTrace
public import CatLib.TensorCategory.GrothendieckBasis
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-! # The pivotal character (EGNO 4.7.12–13)

Additivity for short exact sequences makes pivotal dimension descend to the
Grothendieck ring, even when an object need not split into its composition factors.
Only the integrality argument needs a finite set of simple classes.
-/

@[expose] public section
noncomputable section
namespace CatLib.PivotalStructure
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [IsTensorCategory k C]
  (p : PivotalStructure C)

include k in
/-- Multiplicativity before identifying endomorphisms of the unit with scalars. -/
theorem dim_tensor (X Y : C) : p.dim (X ⊗ Y) = p.dim X * p.dim Y := by
  unfold dim
  rw [p.tensor]
  exact leftQuantumTrace_tensor k _ _

/-- The ring character induced by pivotal dimension on the exact Grothendieck ring. -/
def character : GrothendieckRing C →+* k :=
  GrothendieckRing.lift (fun X => (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (p.dim X))
    (fun e => congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm
      (pivotalDimension_iso p e))
    (fun S h => by rw [p.dim_shortExact S h, map_add])
    (fun X Y => by rw [p.dim_tensor k X Y, map_mul])
    (by rw [p.dim_unit, map_one])

@[simp] theorem character_of (X : C) : p.character k (GrothendieckRing.of X) =
    (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (p.dim X) :=
  GrothendieckRing.lift_of ..

/-- A finite set of simple classes already suffices for EGNO 4.7.13. -/
theorem dim_isIntegral [Finite (SimpleClass C)] (X : C) :
    IsIntegral ℤ ((TensorCategory.unitEndEquiv (k := k) (C := C)).symm (p.dim X)) := by
  let := Fintype.ofFinite (SimpleClass C)
  let := Module.Finite.of_basis (GrothendieckRing.compositionBasis (C := C) k)
  rw [← p.character_of k X]
  exact (IsIntegral.of_finite ℤ (GrothendieckRing.of X)).map (p.character k).toIntAlgHom

end CatLib.PivotalStructure
