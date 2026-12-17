/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:06:37 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.Folds

/-! # Evaluations on tensor products

The positive and negative folds of a tensor product are nested pairs of
folds. The interchanger compares the two possible mixed closures. Together
these imply proportionality on the entire endomorphism space of the
identity at the product, even when the product is decomposable.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B} {X Y : B}
    {f : X ⟶ Y}

namespace Compatible
variable {P : Planar B} (c : Compatible P)
include c

theorem region_right_change {D E : B} (p : D = E) (z : 𝟙 X ⟶ 𝟙 X) :
    P.transfer (eqToHom (congrArg (G.obj X) p)) (mapRegion (rightTensor G D) z) =
      mapRegion (rightTensor G E) z := by
  subst E
  exact c.transfer_id _

theorem region_left_change {D E : B} (p : D = E) (z : 𝟙 X ⟶ 𝟙 X) :
    P.transfer (eqToHom (congrArg (fun A => G.obj A X) p)) (mapRegion (leftTensor G D) z) =
      mapRegion (leftTensor G E) z := by
  subst E
  exact c.transfer_id _

theorem region_RR (G : MonoidStructure B) (D E : B) (z : 𝟙 X ⟶ 𝟙 X) :
    P.transfer (eqToHom (G.assoc_obj X D E).symm) (mapRegion (rightTensor G (G.obj D E)) z) =
      mapRegion (rightTensor G E) (mapRegion (rightTensor G D) z) := by
  have h := c.tensorRegion_assoc G z (𝟙 (𝟙 D)) (𝟙 (𝟙 E))
  rw [tensorRegion_id, tensorRegion_right, tensorRegion_right, tensorRegion_right] at h
  rw [← h]
  exact c.transfer_cancel _ _

theorem region_LL (G : MonoidStructure B) (D E : B) (z : 𝟙 X ⟶ 𝟙 X) :
    P.transfer (G.α D E X) (mapRegion (leftTensor G (G.obj D E)) z) =
      mapRegion (leftTensor G D) (mapRegion (leftTensor G E) z) := by
  have h := c.tensorRegion_assoc G (𝟙 (𝟙 D)) (𝟙 (𝟙 E)) z
  rw [tensorRegion_id, tensorRegion_left, tensorRegion_left, tensorRegion_left] at h
  exact h

end Compatible

namespace Surface
variable (S : Surface G)

/-- Tensor laws for the positive folds (Douglas–Reutter C2–C3), allowing
isomorphisms of the composite 1-cells. The transports change only
the parenthesization, tensor unit, and name of the dual. -/
structure PositiveNested where
  dual_tensor (X Y : B) : S.dual (G.obj X Y) = G.obj (S.dual Y) (S.dual X)
  positive (X Y : B) : (S.positive (G.obj X Y)).ev ≅
    eqToHom (congrArg (G.obj (G.obj X Y)) (dual_tensor X Y)) ≫
    eqToHom (G.assoc_obj (G.obj X Y) (S.dual Y) (S.dual X)).symm ≫
    G.R (contractRight X (S.positive Y).ev) (S.dual X) ≫ (S.positive X).ev

/-- Tensor laws for both orientations of the folds. Under object
involutivity, `PositiveNested.toNested` supplies the negative law. -/
structure Nested extends S.PositiveNested where
  negative (X Y : B) : (S.negative (G.obj X Y)).ev ≅
    eqToHom (congrArg (fun A => G.obj A (G.obj X Y)) (dual_tensor X Y)) ≫
    G.α (S.dual Y) (S.dual X) (G.obj X Y) ≫
    G.L (S.dual Y) (contractLeft (S.negative X).ev Y) ≫ (S.negative Y).ev

variable {S} (n : S.Nested) (c : S.Circular)

include n in
theorem Nested.back (z : 𝟙 (G.obj X Y) ⟶ 𝟙 (G.obj X Y)) :
    S.backCap z = S.backCap (S.closeRight z) := by
  rw [S.backCap_transfer, S.backCap_transfer, S.planar.transfer_iso (n.positive X Y),
    S.compatible.transfer_comp, S.compatible.transfer_comp, S.compatible.transfer_comp,
    S.compatible.region_right_change (n.dual_tensor X Y), S.compatible.region_RR]
  erw [Compatible.transfer_map (S.right _)]
  rfl

include n in
theorem Nested.front (z : 𝟙 (G.obj X Y) ⟶ 𝟙 (G.obj X Y)) :
    S.frontCap z = S.frontCap (S.closeLeft z) := by
  rw [S.frontCap_transfer, S.frontCap_transfer, S.planar.transfer_iso (n.negative X Y),
    S.compatible.transfer_comp, S.compatible.transfer_comp, S.compatible.transfer_comp,
    S.compatible.region_left_change (n.dual_tensor X Y), S.compatible.region_LL]
  erw [Compatible.transfer_map (S.left _)]
  rfl

variable (k : Type*) [Field k] [IsAlgClosed k] [∀ X Y : B, Abelian (X ⟶ Y)]
  [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B]
  [SimpleObject G.unit] (lin : TensorLinear k G)

include c in
theorem Circular.mixed (z : 𝟙 (G.obj X Y) ⟶ 𝟙 (G.obj X Y)) :
    S.F k lin X (S.closeRight z) = S.Bval k lin Y (S.closeLeft z) :=
  congrArg (scalar k G.unit) ((c.front_eq _).trans ((S.mixed z).trans (c.back_eq _).symm))

include n c in
/-- Chen, Lemma 4.3. After closing one end at a time, each simple
boundary contributes one factor to the back/front ratio. -/
theorem Nested.product [SimpleObject X] [SimpleObject Y]
    (z : 𝟙 (G.obj X Y) ⟶ 𝟙 (G.obj X Y)) :
    S.Bval k lin _ z = (S.ratio k lin X * S.ratio k lin Y) * S.F k lin _ z := by
  have h : S.Bval k lin _ z = S.Bval k lin X (S.closeRight z) :=
    congrArg (scalar k G.unit) ((c.back_eq _).trans ((n.back z).trans (c.back_eq _).symm))
  have e : S.F k lin _ z = S.F k lin Y (S.closeLeft z) :=
    congrArg (scalar k G.unit) ((c.front_eq _).trans ((n.front z).trans (c.front_eq _).symm))
  rw [h, e, S.Bval_eq_ratio, c.mixed, S.Bval_eq_ratio, mul_assoc]

include n c in
/-- Every simple object mapping nontrivially to a product of simples
realizes the product of their sphere ratios. -/
theorem Nested.ratio_tensor [SimpleObject X] [SimpleObject Y] {Z : B} [SimpleObject Z]
    {j : Z ⟶ G.obj X Y} (hj : ¬ Limits.IsZero j) :
    S.ratio k lin Z = S.ratio k lin X * S.ratio k lin Y :=
  c.ratio_of_map k lin hj (n.product c k lin)

end Surface
end CatLib.TwoCategory.StateSum
