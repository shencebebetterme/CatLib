/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:09:57 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.NestedFolds
public import CatLib.TwoCategory.StateSum.Pivotal.Gram

/-! # Multiplicativity of sphere values

The right partial closure of an identity is a scalar identity: tensor the
right dimension of the fold with the untouched object. No simplicity of
either tensor factor is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B} {X Y : B}
    {f : X ⟶ Y}

section
variable {k : Type*} [Field k] [∀ X Y : B, Preadditive (X ⟶ Y)]
  [∀ X Y : B, Linear k (X ⟶ Y)]

omit [Strict B] in
theorem mapRegion_smul (T : B ⥤ᵖ B) [(T.mapFunctor X X).Additive] [(T.mapFunctor X X).Linear k]
    (r : k) (z : 𝟙 X ⟶ 𝟙 X) : mapRegion T (r • z) = r • mapRegion T z := by
  have e : T.map₂ (r • z) = r • T.map₂ z :=
    map_smul ((T.mapFunctor X X).mapLinearMap k) r z
  rw [mapRegion, e, Linear.smul_comp, Linear.comp_smul]
  rfl

omit [Strict B] in
theorem Planar.transfer_smul [LocallyLinear k B] (P : Planar B)
    (f : X ⟶ Y) (r : k) (z : 𝟙 X ⟶ 𝟙 X) :
    P.transfer f (r • z) = r • P.transfer f z := by
  rw [transfer, sourceAction_smul]
  exact map_smul ((P.rightTrace k X Y).tr f) r _

end

variable {P : Planar B}
omit [Strict B] in
theorem Compatible.transfer_transport_id (c : Compatible P) (p : X = Y) :
    P.transfer (eqToHom p) (𝟙 (𝟙 X)) = 𝟙 (𝟙 Y) := by
  subst Y
  exact c.transfer_id _

namespace Surface
variable {S : Surface G} (c : S.Circular) (n : S.Nested)
variable (k : Type*) [Field k] [IsAlgClosed k] [∀ X Y : B, Abelian (X ⟶ Y)]
  [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B]
  [SimpleObject G.unit] (lin : TensorLinear k G)

include c in
/-- The back value of a sphere is the right dimension of its positive fold. -/
theorem Circular.Bval_id (X : B) :
    S.Bval k lin X (𝟙 _) = S.planar.rightDim k (S.positive X).ev := by
  change scalar k _ (S.back _) = _
  erw [c.back_eq, S.backCap_transfer, mapRegion_id, Planar.transfer, sourceAction_id]
  rfl

include c in
/-- The front value is the right dimension of the opposite fold. -/
theorem Circular.F_id (X : B) :
    S.F k lin X (𝟙 _) = S.planar.rightDim k (S.negative X).ev := by
  change scalar k _ (S.front _) = _
  erw [c.front_eq, S.frontCap_transfer, mapRegion_id, Planar.transfer, sourceAction_id]
  rfl

include c in
theorem Circular.closeRight_id (X Y : B) :
    S.closeRight (𝟙 (𝟙 (G.obj X Y))) = S.Bval k lin Y (𝟙 _) • 𝟙 (𝟙 X) := by
  let := LocallyFiniteSemisimple.finite (k := k) G.unit G.unit
  let := lin.left_add
  let := lin.left_linear
  erw [closeRight, mapRegion_id, contractRight, S.compatible.transfer_comp,
    S.compatible.transfer_comp, S.compatible.transfer_transport_id, c.Bval_id]
  have h := Compatible.transfer_map (S.left X) (S.positive Y).ev (𝟙 _)
  rw [mapRegion_id] at h
  erw [h]
  rw [Planar.transfer.eq_def S.planar (S.positive Y).ev, Planar.rightDim, sourceAction_id]
  obtain ⟨a,ha⟩ := endomorphism_simple_eq_smul_id k
    ((S.planar.dual (S.positive Y).ev).right (𝟙 _))
  erw [← ha, mapRegion_smul, mapRegion_id, S.planar.transfer_smul,
    S.compatible.transfer_transport_id, map_smul, scalar_id, smul_eq_mul, mul_one]

include n c in
/-- The sphere of a tensor product evaluates to the product of the two
sphere values, including for nonsimple factors. -/
theorem Nested.Bval_tensor (X Y : B) :
    S.Bval k lin (G.obj X Y) (𝟙 _) = S.Bval k lin X (𝟙 _) * S.Bval k lin Y (𝟙 _) := by
  have h : S.Bval k lin (G.obj X Y) (𝟙 _) = S.Bval k lin X (S.closeRight (𝟙 (𝟙 (G.obj X Y)))) :=
    congrArg (scalar k G.unit) ((c.back_eq _).trans ((n.back _).trans (c.back_eq _).symm))
  rw [h, c.closeRight_id k lin, map_smul, smul_eq_mul, mul_comm]

end Surface
end CatLib.TwoCategory.StateSum
