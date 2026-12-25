/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:39:19 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Twisting.ThreeInputs

/-! # The nonabelian cocycle equation on a monoidal functor

Davydov, [*Twisting of monoidal structures*](https://arxiv.org/abs/q-alg/9703001), §§3–4.
Factor the two paths of the twisted tensorator diagram through the untwisted paths.
Cancelling the latter gives the even and odd products in their indicated order.
-/

@[expose] public section
noncomputable section
namespace CatLib.Twisting
open CategoryTheory Category TensorReassociation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

variable {A : TensorReassociation C} {B : TensorReassociation D} {F : C ⥤ D}
  (p q : A.Comparison B F)
variable (a : Aut (two B F))

/-- The candidate tensorator obtained by twisting by `a`. -/
def twist : two B F ≅ pair A ⋙ F := a.asIso.symm ≪≫ constraint p

/-- The tensorator axiom without the unit. -/
def Compatible (u : two B F ≅ pair A ⋙ F) : Prop :=
  ∀ X Y Z, B.right (u.hom.app (X,Y)) (F.obj Z) ≫
      u.hom.app (A.tensor X Y,Z) ≫ F.map (A.α X Y Z) =
    B.α (F.obj X) (F.obj Y) (F.obj Z) ≫ B.left (F.obj X) (u.hom.app (Y,Z)) ≫
      u.hom.app (X,A.tensor Y Z)

theorem compatible_constraint : Compatible (constraint p) := p.assoc

/-- A candidate satisfying the axiom is exactly a comparison. -/
def ofCompatible (u : two B F ≅ pair A ⋙ F) (h : Compatible u) : A.Comparison B F where
  μ X Y := u.app (X,Y)
  natural {X X' Y Y'} f g := u.hom.naturality ((f,g) : (X,Y) ⟶ (X',Y'))
  assoc := h

theorem aut_inv_eq_iff (x y : Aut F) :
    x = y ↔ ∀ X, x.asIso.inv.app X = y.asIso.inv.app X :=
  inv_inj.symm.trans (aut_eq_iff x⁻¹ y⁻¹)

theorem inv_mul_app (x y : Aut F) (X : C) :
    (x * y).asIso.inv.app X = (x⁻¹).asIso.hom.app X ≫ (y⁻¹).asIso.hom.app X := rfl

theorem leftPath (X Y Z : C) :
    (face23 B F a * face21 p a).asIso.inv.app ((X,Y),Z) ≫
        B.right (p.μ X Y).hom (F.obj Z) ≫ (p.μ (A.tensor X Y) Z).hom ≫ F.map (A.α X Y Z) =
      B.right ((twist p a).hom.app (X,Y)) (F.obj Z) ≫
        (twist p a).hom.app (A.tensor X Y,Z) ≫ F.map (A.α X Y Z) := by
  rw [inv_mul_app, ← map_inv, ← map_inv, face23_hom, face21_hom]
  change _ = B.right (a.asIso.inv.app (X,Y) ≫ (p.μ X Y).hom) _ ≫
    (a.asIso.inv.app (A.tensor X Y,Z) ≫ (p.μ (A.tensor X Y) Z).hom) ≫ _
  simp only [assoc, B.right_comp]
  rw [← assoc (B.right (p.μ X Y).inv _), ← B.right_comp, Iso.inv_hom_id]
  have h (U V : D) : B.right (𝟙 U) V = 𝟙 _ := B.map_id U V
  rw [h, id_comp]
  rfl

variable [B.Coherent]

theorem rightPath (X Y Z : C) :
    (face20 B F a * face22 p a).asIso.inv.app ((X,Y),Z) ≫
        B.α (F.obj X) (F.obj Y) (F.obj Z) ≫
          B.left (F.obj X) (p.μ Y Z).hom ≫ (p.μ X (A.tensor Y Z)).hom =
      B.α (F.obj X) (F.obj Y) (F.obj Z) ≫ B.left (F.obj X) ((twist p a).hom.app (Y,Z)) ≫
        (twist p a).hom.app (X,A.tensor Y Z) := by
  rw [inv_mul_app, ← map_inv, ← map_inv, face20_hom, face22_hom]
  change _ = _ ≫ B.left _ (a.asIso.inv.app (Y,Z) ≫ (p.μ Y Z).hom) ≫
    (a.asIso.inv.app (X,A.tensor Y Z) ≫ (p.μ X (A.tensor Y Z)).hom)
  simp only [assoc, B.left_comp, IsIso.inv_hom_id_assoc]
  rw [← assoc (B.left _ (p.μ Y Z).inv), ← B.left_comp, Iso.inv_hom_id]
  have h (U V : D) : B.left U (𝟙 V) = 𝟙 _ := B.map_id U V
  rw [h, id_comp]
  rfl

theorem twoCycle_iff : TwoCycle p a ↔ Compatible (twist p a) := by
  unfold TwoCycle Compatible
  rw [aut_inv_eq_iff]
  constructor
  · intro h X Y Z
    rw [← leftPath, ← rightPath, h, p.assoc]
  · rintro h ⟨⟨X,Y⟩,Z⟩
    have : IsIso (B.left (F.obj X) (p.μ Y Z).hom) := (B.tensorLeft _).map_isIso _
    apply (cancel_mono (B.α (F.obj X) (F.obj Y) (F.obj Z) ≫
      B.left (F.obj X) (p.μ Y Z).hom ≫ (p.μ X (A.tensor Y Z)).hom)).mp
    rw [rightPath, ← p.assoc, leftPath, h]

omit [B.Coherent] in
/-- Twisting recovers the second tensorator. -/
theorem twist_diff : twist p (tensorDiff p q) = constraint q :=
  (coordinates (constraint p)).left_inv (constraint q)

theorem twoCycle_diff : TwoCycle p (tensorDiff p q) :=
  (twoCycle_iff _ _).mpr (by rw [twist_diff]; exact compatible_constraint _)

/-- Davydov §4. `Q(c,−)` identifies *all* tensorators on the underlying functor with
the solutions of the degree-two equation. -/
def tensoratorEquiv : A.Comparison B F ≃ {a // TwoCycle p a} where
  toFun t := ⟨tensorDiff p t, twoCycle_diff p t⟩
  invFun b := ofCompatible (twist p b.val) ((twoCycle_iff _ _).mp b.property)
  left_inv t := constraint_injective (twist_diff p t)
  right_inv b := Subtype.ext ((coordinates (constraint p)).right_inv b.val)

theorem tensoratorEquiv_apply :
    (tensoratorEquiv p q).val = tensorDiff p q := rfl

end CatLib.Twisting
