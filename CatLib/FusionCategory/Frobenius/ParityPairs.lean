/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 15:38:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ParityExchange

/-! # Homogeneous coefficients in a parity corner

A morphism is an ordinary linear tensor of morphisms in equal degree.
The two degrees are kept orthogonal even when the chosen units coincide.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Exchange
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {k A : Type*} [CommRing k] [Category* A] [Preadditive A] [Linear k A]
    [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
local notation "L" => LinearTensorProduct k A A

/-- Objects allowed at the two parities, with the cut unit in degree zero. -/
structure Cut (k A : Type*) [CommRing k] [Category* A] [Preadditive A] [Linear k A]
    [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] where
  unit : LinearTensorProduct k A A
  u : Retract unit (𝟙_ (LinearTensorProduct k A A))
  allowed : Bool → LinearTensorProduct k A A → Prop
  one : allowed false unit
  mul {g h X Y} : allowed g X → allowed h Y → allowed (g ^^ h) (X ⊗ (act g).obj Y)
  left {g X} : allowed g X → IsIso (u.i ▷ X)
  right {g X} : allowed g X → IsIso (X ◁ (act g).map u.i)

/-- A homogeneous pair before adjoining finite sums. -/
structure Pair (D : Cut k A) where
  deg : Bool
  val : L
  ok : D.allowed deg val

namespace Pair
variable {D : Cut k A}
local notation "P" => Pair D

def maps (X Y : P) : Submodule k (X.val ⟶ Y.val) where
  carrier := { f | X.deg ≠ Y.deg → f = 0 }
  zero_mem' _ := rfl
  add_mem' {x y} hx hy h := by rw [hx h, hy h, add_zero]
  smul_mem' r x hx h := by rw [hx h, smul_zero]

instance : Category P where
  Hom X Y := ↥(maps X Y)
  id X := ⟨𝟙 X.val, fun ne => (ne rfl).elim⟩
  comp {X Y Z} f g := ⟨f.val ≫ g.val, fun h => by
    by_cases e : X.deg = Y.deg
    · rw [g.property (fun a => h (e.trans a)), comp_zero]
    · rw [f.property e, zero_comp]⟩
  id_comp f := Subtype.ext (Category.id_comp _)
  comp_id f := Subtype.ext (Category.comp_id _)
  assoc f g h := Subtype.ext (Category.assoc _ _ _)

instance : Preadditive P where
  homGroup X Y := inferInstanceAs (AddCommGroup ↥(maps X Y))
  add_comp _ _ _ _ _ _ := Subtype.ext (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (Preadditive.comp_add _ _ _ _ _ _)

instance : Linear k P where
  homModule X Y := inferInstanceAs (Module k ↥(maps X Y))
  smul_comp _ _ _ r _ _ := Subtype.ext (Linear.smul_comp _ _ _ r _ _)
  comp_smul _ _ _ _ r _ := Subtype.ext (Linear.comp_smul _ _ _ _ r _)

abbrev hom {X Y : P} (f : X ⟶ Y) : X.val ⟶ Y.val := f.val

theorem ext {X Y : P} {f g : X ⟶ Y} (h : hom f = hom g) : f = g := Subtype.ext h

theorem off {X Y : P} (h : X.deg ≠ Y.deg) (f : X ⟶ Y) : f = 0 := ext (f.property h)

def lift {X Y : P} (e : X.deg = Y.deg) (f : X.val ⟶ Y.val) : X ⟶ Y :=
  ⟨f,fun ne => (ne e).elim⟩

def iso {X Y : P} (e : X.deg = Y.deg) (f : X.val ≅ Y.val) : X ≅ Y where
  hom := lift e f.hom
  inv := lift e.symm f.inv
  hom_inv_id := ext f.hom_inv_id
  inv_hom_id := ext f.inv_hom_id

def prod (X Y : P) : P :=
  ⟨X.deg ^^ Y.deg, X.val ⊗ (act X.deg).obj Y.val, D.mul X.ok Y.ok⟩

def twist {X Y : P} (f : X ⟶ Y) (Z : P) : prod X Z ⟶ prod Y Z :=
  if e : X.deg = Y.deg then
    lift (congrArg (· ^^ Z.deg) e)
      (hom f ▷ (act X.deg).obj Z.val ≫ Y.val ◁ eqToHom (congrArg (fun b => (act b).obj Z.val) e))
  else 0

def fixed (X : P) {Y Z : P} (f : Y ⟶ Z) : prod X Y ⟶ prod X Z :=
  ⟨X.val ◁ (act X.deg).map (hom f), fun ne => by
    have h : Y.deg ≠ Z.deg := fun e => ne (congrArg (X.deg ^^ ·) e)
    rw [off h f, show hom (0 : Y ⟶ Z) = 0 from rfl, Functor.map_zero,
      MonoidalPreadditive.whiskerLeft_zero]⟩

def one (D : Cut k A) : Pair D := ⟨false,D.unit,D.one⟩

def leftIso (X : P) : D.unit ⊗ X.val ≅ X.val :=
  letI := D.left X.ok
  asIso (D.u.i ▷ X.val) ≪≫ λ_ X.val

def rightIso (X : P) : X.val ⊗ (act X.deg).obj D.unit ≅ X.val := by
  letI := D.right X.ok
  refine asIso (X.val ◁ (act X.deg).map D.u.i) ≪≫ whiskerLeftIso X.val ?_ ≪≫ ρ_ X.val
  cases X.deg <;> exact Iso.refl _

instance : MonoidalCategoryStruct P where
  tensorObj := prod
  whiskerLeft X _ _ f := fixed X f
  whiskerRight f Z := twist f Z
  tensorHom f g := twist f _ ≫ fixed _ g
  tensorUnit := one D
  associator X Y Z := iso (Bool.xor_assoc X.deg Y.deg Z.deg) (assoc X.deg Y.deg X.val Y.val Z.val)
  leftUnitor X := iso (Bool.false_xor X.deg) (leftIso X)
  rightUnitor X := iso (Bool.xor_false X.deg) (rightIso X)

@[simp] theorem hom_id (X : P) : hom (𝟙 X) = 𝟙 _ := rfl
@[simp] theorem hom_comp {X Y Z : P} (f : X ⟶ Y) (g : Y ⟶ Z) :
    hom (f ≫ g) = hom f ≫ hom g := rfl
@[simp] theorem hom_zero (X Y : P) : hom (0 : X ⟶ Y) = 0 := rfl
@[simp] theorem hom_add {X Y : P} (f g : X ⟶ Y) : hom (f+g) = hom f + hom g := rfl
@[simp] theorem hom_smul {X Y : P} (r : k) (f : X ⟶ Y) : hom (r • f) = r • hom f := rfl

theorem hom_left (X : P) {Y Z : P} (f : Y ⟶ Z) :
    hom (X ◁ f) = X.val ◁ (act X.deg).map (hom f) := rfl

theorem hom_right {g : Bool} {x y : L} {hx : D.allowed g x} {hy : D.allowed g y}
    (f : (⟨g,x,hx⟩ : P) ⟶ ⟨g,y,hy⟩) (Z : P) :
    hom (f ▷ Z) = hom f ▷ (act g).obj Z.val := by
  change hom (twist f Z) = _
  rw [twist,dite_eq_left rfl]
  change hom f ▷ _ ≫ _ ◁ eqToHom (congrArg (fun b => (act b).obj Z.val) (rfl : g = g)) = _
  rw [eqToHom_refl,whiskerLeft_id,Category.comp_id]

theorem hom_tensor {g : Bool} {x y : L} {hx : D.allowed g x} {hy : D.allowed g y}
    (f : (⟨g,x,hx⟩ : P) ⟶ ⟨g,y,hy⟩) {Z W : P} (b : Z ⟶ W) :
    hom (f ⊗ₘ b) = hom f ⊗ₘ (act g).map (hom b) := by
  change hom ((f ▷ Z) ≫ (⟨g,y,hy⟩ : P) ◁ b) = _
  rw [hom_comp,hom_right,hom_left,tensorHom_def]

theorem zero_right (X Y Z : P) : (0 : X ⟶ Y) ▷ Z = 0 := by
  change twist _ _ = _
  unfold twist
  split
  · apply ext
    change (0 : X.val ⟶ Y.val) ▷ _ ≫ _ = 0
    rw [MonoidalPreadditive.zero_whiskerRight, zero_comp]
  · rfl

theorem left_zero (X Y Z : P) : X ◁ (0 : Y ⟶ Z) = 0 := by
  apply ext
  rw [hom_left, hom_zero, Functor.map_zero, MonoidalPreadditive.whiskerLeft_zero,hom_zero]

theorem tensor_zero {X Y : P} (f : X ⟶ Y) (Z W : P) : f ⊗ₘ (0 : Z ⟶ W) = 0 := by
  change f ▷ _ ≫ Y ◁ (0 : Z ⟶ W) = _
  rw [left_zero,comp_zero]

theorem zero_tensor (X Y : P) {Z W : P} (b : Z ⟶ W) : (0 : X ⟶ Y) ⊗ₘ b = 0 := by
  change (0 : X ⟶ Y) ▷ _ ≫ _ = _
  rw [zero_right,zero_comp]

end Pair
end CatLib.Frobenius.Exchange
