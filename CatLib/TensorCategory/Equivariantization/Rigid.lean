/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:02:37 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization
public import CatLib.CategoryTheory.Monoidal.Duality.PairingTransport
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-! # Duality in equivariantization

A strong monoidal action transports each dual pair `X ⊣ Y` to
`T g X ⊣ T g Y`. Given equivariance at one end, the unique comparison at
the other end preserving the cup also preserves the cap. Uniqueness gives
the multiplication law. Neither finiteness of `G` nor averaging is needed.

See Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories*, §4.15.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
namespace CatLib

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Preservation of the cup composes under two tensor endofunctors. -/
theorem pairing_cup_comp (F H : C ⥤ C) [F.Monoidal] [H.Monoidal] {X Y : C}
    [ExactPairing X Y] {i : F.obj X ⟶ X} {j : F.obj Y ⟶ Y}
    {i' : H.obj X ⟶ X} {j' : H.obj Y ⟶ Y}
    (hf : (mapExactPairing F X Y).coevaluation' ≫ (i ⊗ₘ j) = η_ X Y)
    (hh : (mapExactPairing H X Y).coevaluation' ≫ (i' ⊗ₘ j') = η_ X Y) :
    (mapExactPairing (H ⋙ F) X Y).coevaluation' ≫
      ((F.map i' ≫ i) ⊗ₘ (F.map j' ≫ j)) = η_ X Y := by
  rw [← tensorHom_comp_tensorHom]
  change (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ≫ _ = _ at hf
  change (ε H ≫ H.map (η_ X Y) ≫ δ H X Y) ≫ _ = _ at hh
  change (ε (H ⋙ F) ≫ F.map (H.map (η_ X Y)) ≫ δ (H ⋙ F) X Y) ≫ _ = _
  simp only [comp_ε, comp_δ, Category.assoc] at hf hh ⊢
  rw [δ_natural_assoc, ← F.map_comp_assoc, ← F.map_comp_assoc, ← F.map_comp_assoc]
  simp only [Category.assoc, hh, hf]

/-- A monoidal transformation `F ⟶ H` sends the transported cup of `F` to that of `H`. -/
theorem pairing_cup_natural {F H : C ⥤ C} [F.Monoidal] [H.Monoidal] (a : F ⟶ H)
    [a.IsMonoidal] (X Y : C) [ExactPairing X Y] :
    (mapExactPairing F X Y).coevaluation' ≫ (a.app X ⊗ₘ a.app Y) =
      (mapExactPairing H X Y).coevaluation' := by
  have h : δ F X Y ≫ (a.app X ⊗ₘ a.app Y) = a.app _ ≫ δ H X Y := by
    apply (cancel_epi (μ F X Y)).1
    rw [μ_δ_assoc, ← Category.assoc, NatTrans.IsMonoidal.tensor, Category.assoc, μ_δ,
      Category.comp_id]
  change (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ≫ _ = ε H ≫ H.map (η_ X Y) ≫ δ H X Y
  simp only [Category.assoc]
  rw [h, a.naturality_assoc, ← Category.assoc, NatTrans.IsMonoidal.unit]

namespace EquivariantObject
open CategoricalGroupAction

variable {G : Type*} [Group G] [CategoricalGroupAction G C] [MonoidalGroupAction G C]

/-- If every pair `(u g,v g)` identifies the transported cup with the original
one, their composites and the product comparison have equal action on the cup. -/
theorem cup_mul {X Y : C} [ExactPairing X Y]
    (u : ∀ g : G, (act C g).obj X ≅ X) (v : ∀ g : G, (act C g).obj Y ≅ Y)
    (hc : ∀ g, (mapExactPairing (act C g) X Y).coevaluation' ≫
      ((u g).hom ⊗ₘ (v g).hom) = η_ X Y) (g h : G) :
    let p := mapExactPairing (act C h ⋙ act C g) X Y
    p.coevaluation' ≫ (((act C g).map (u h).hom ≫ (u g).hom) ⊗ₘ
      ((act C g).map (v h).hom ≫ (v g).hom)) =
    p.coevaluation' ≫ (((mulIso C g h).hom.app X ≫ (u (g*h)).hom) ⊗ₘ
      ((mulIso C g h).hom.app Y ≫ (v (g*h)).hom)) := by
  dsimp only
  rw [pairing_cup_comp _ _ (hc g) (hc h), ← tensorHom_comp_tensorHom, ← Category.assoc,
    pairing_cup_natural, hc]

/-- Equivariance of a given right dual. The underlying object is exactly `Y`. -/
def rightOfPairing (X : EquivariantObject G C) (Y : C) [ExactPairing X.obj Y] :
    EquivariantObject G C where
  obj := Y
  u g := (exists_pairing_right (mapExactPairing (act C g) X.obj Y)
    (inferInstance : ExactPairing X.obj Y) (X.u g)).choose
  mul g h := by
    let v (t : G) := (exists_pairing_right (mapExactPairing (act C t) X.obj Y)
      (inferInstance : ExactPairing X.obj Y) (X.u t)).choose
    have eq := cup_mul X.u v (fun t ↦ (exists_pairing_right (mapExactPairing (act C t)
      X.obj Y) (inferInstance : ExactPairing X.obj Y) (X.u t)).choose_spec.1) g h
    dsimp only at eq
    rw [X.mul] at eq
    exact pairing_right_ext _ ((mulIso C g h).app X.obj ≪≫ X.u (g*h)) eq

/-- Equivariance of a given left dual. The underlying object is exactly `X`. -/
def leftOfPairing (X : C) (Y : EquivariantObject G C) [ExactPairing X Y.obj] :
    EquivariantObject G C where
  obj := X
  u g := (exists_pairing_left (mapExactPairing (act C g) X Y.obj)
    (inferInstance : ExactPairing X Y.obj) (Y.u g)).choose
  mul g h := by
    let u (t : G) := (exists_pairing_left (mapExactPairing (act C t) X Y.obj)
      (inferInstance : ExactPairing X Y.obj) (Y.u t)).choose
    have eq := cup_mul u Y.u (fun t ↦ (exists_pairing_left (mapExactPairing (act C t)
      X Y.obj) (inferInstance : ExactPairing X Y.obj) (Y.u t)).choose_spec.1) g h
    dsimp only at eq
    rw [Y.mul] at eq
    exact pairing_left_ext _ ((mulIso C g h).app Y.obj ≪≫ Y.u (g*h)) eq

/-- A cup and cap preserved by each `T g` lift to an exact pairing in `Cᴳ`. -/
@[instance_reducible] def liftPairing (X Y : EquivariantObject G C) [ExactPairing X.obj Y.obj]
    (h : ∀ g, (mapExactPairing (act C g) X.obj Y.obj).coevaluation' ≫
        ((X.u g).hom ⊗ₘ (Y.u g).hom) = η_ X.obj Y.obj ∧
      ((Y.u g).hom ⊗ₘ (X.u g).hom) ≫ ε_ X.obj Y.obj =
        (mapExactPairing (act C g) X.obj Y.obj).evaluation') :
    ExactPairing X Y := by
  let ev : Y ⊗ X ⟶ 𝟙_ (EquivariantObject G C) :=
    ⟨ε_ X.obj Y.obj, fun g ↦ by
      change (δ (act C g) _ _ ≫ ((Y.u g).hom ⊗ₘ (X.u g).hom)) ≫ ε_ X.obj Y.obj =
        (act C g).map (ε_ X.obj Y.obj) ≫ η (act C g)
      rw [Category.assoc, (h g).2]
      change δ (act C g) _ _ ≫ μ (act C g) _ _ ≫ _ = _
      rw [δ_μ_assoc]⟩
  let coev : 𝟙_ (EquivariantObject G C) ⟶ X ⊗ Y :=
    ⟨η_ X.obj Y.obj, fun g ↦ by
      change η (act C g) ≫ η_ X.obj Y.obj =
        (act C g).map (η_ X.obj Y.obj) ≫ δ (act C g) _ _ ≫ ((X.u g).hom ⊗ₘ (Y.u g).hom)
      apply (cancel_epi (ε (act C g))).mp
      rw [ε_η_assoc]
      have hc := (h g).1
      change (ε (act C g) ≫ (act C g).map (η_ X.obj Y.obj) ≫ δ (act C g) _ _) ≫ _ = _ at hc
      simpa only [Category.assoc] using hc.symm⟩
  let : ExactPairing ((forget G C).obj X) ((forget G C).obj Y) :=
    inferInstanceAs (ExactPairing X.obj Y.obj)
  exact ExactPairing.ofFaithful (forget G C) ev coev
    (by change ε_ X.obj Y.obj = 𝟙 _ ≫ ε_ X.obj Y.obj ≫ 𝟙 _; simp)
    (by change η_ X.obj Y.obj = 𝟙 _ ≫ η_ X.obj Y.obj ≫ 𝟙 _; simp)

/-- Lift a specified pairing `X ⊣ Y` with equivariance already given on `X`. -/
@[instance_reducible] def exactRight (X : EquivariantObject G C) (Y : C)
    [p : ExactPairing X.obj Y] : ExactPairing X (rightOfPairing X Y) :=
  @liftPairing C _ _ G _ _ _ X (rightOfPairing X Y) p fun g ↦
    (exists_pairing_right (mapExactPairing (act C g) X.obj Y) p (X.u g)).choose_spec

/-- Lift a specified pairing `X ⊣ Y` with equivariance already given on `Y`. -/
@[instance_reducible] def exactLeft (X : C) (Y : EquivariantObject G C)
    [p : ExactPairing X Y.obj] : ExactPairing (leftOfPairing X Y) Y :=
  @liftPairing C _ _ G _ _ _ (leftOfPairing X Y) Y p fun g ↦
    (exists_pairing_left (mapExactPairing (act C g) X Y.obj) p (Y.u g)).choose_spec

/-- Right rigidity descends by lifting the equivariance to `Xᘁ`. -/
instance rightRigid [RightRigidCategory C] : RightRigidCategory (EquivariantObject G C) where
  rightDual X := { rightDual := rightOfPairing X (X.objᘁ), exact := exactRight X (X.objᘁ) }

/-- Left rigidity descends by lifting the equivariance to `ᘁX`. -/
instance leftRigid [LeftRigidCategory C] : LeftRigidCategory (EquivariantObject G C) where
  leftDual X := { leftDual := leftOfPairing (ᘁX.obj) X, exact := exactLeft (ᘁX.obj) X }

instance rigid [RigidCategory C] : RigidCategory (EquivariantObject G C) where
  toRightRigidCategory := rightRigid
  toLeftRigidCategory := leftRigid

@[simp] theorem rightDual_obj [RightRigidCategory C] (X : EquivariantObject G C) :
    (Xᘁ : EquivariantObject G C).obj = (X.objᘁ : C) := rfl

@[simp] theorem leftDual_obj [LeftRigidCategory C] (X : EquivariantObject G C) :
    (ᘁX : EquivariantObject G C).obj = (ᘁX.obj : C) := rfl

end EquivariantObject
end CatLib
