/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:15:06 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Comma
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! # A faithful adjunction on a category of arrows

Given `T : C ⥤ C`, forget the arrow `X ⟶ T(Y)` and return `X ⊞ Y`.
The right adjoint sends `V` to the projection `V ⊞ T(V) ⟶ T(V)`.
-/

@[expose] public section
noncomputable section
namespace CatLib.Endomorphisms
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u v w
namespace Gluing
open CommaExact
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C] (T : C ⥤ C) [T.Additive]
local notation "A" => Comma (𝟭 C) T

/-- Forget the gluing map, taking the sum of both entries. -/
def total : (A) ⥤ C where
  obj X := X.left ⊞ X.right
  map f := biprod.map f.left f.right
  map_id _ := by ext <;> simp
  map_comp _ _ := by ext <;> simp

instance total_faithful : (total T).Faithful where
  map_injective {X Y} f g h := by
    change biprod.map f.left f.right = biprod.map g.left g.right at h
    apply Comma.hom_ext
    · simpa using congrArg (fun e => (biprod.inl : X.left ⟶ X.left ⊞ X.right) ≫ e ≫
        (biprod.fst : Y.left ⊞ Y.right ⟶ Y.left)) h
    · simpa using congrArg (fun e => (biprod.inr : X.right ⟶ X.left ⊞ X.right) ≫ e ≫
        (biprod.snd : Y.left ⊞ Y.right ⟶ Y.right)) h

instance total_additive : (total T).Additive where
  map_add := by
    intro X Y f g
    change biprod.map (f.left + g.left) (f.right + g.right) =
      biprod.map f.left f.right + biprod.map g.left g.right
    apply biprod.hom_ext <;> simp [Preadditive.add_comp, Preadditive.comp_add]

/-- The cofree object over `V`. -/
def cofree : C ⥤ (A) where
  obj V := ⟨V ⊞ T.obj V, V, biprod.snd⟩
  map f := ⟨biprod.map f (T.map f), f, by simp⟩
  map_id _ := by apply Comma.hom_ext <;> simp; ext <;> simp
  map_comp _ _ := by apply Comma.hom_ext <;> simp; ext <;> simp

instance cofree_additive : (cofree T).Additive where
  map_add := by
    intro X Y f g
    apply Comma.hom_ext
    · change biprod.map (f + g) (T.map (f + g)) = biprod.map f (T.map f) + biprod.map g (T.map g)
      apply biprod.hom_ext <;> simp [Preadditive.add_comp, Preadditive.comp_add]
    · rfl

def pair (X : A) (V : C) : ((total T).obj X ⟶ V) ≃ (X ⟶ (cofree T).obj V) where
  toFun f :=
    ⟨biprod.lift (biprod.inl ≫ f) (X.hom ≫ T.map (biprod.inr ≫ f)), biprod.inr ≫ f, by simp [cofree]⟩
  invFun g := biprod.desc (g.left ≫ biprod.fst) g.right
  left_inv f := by apply biprod.hom_ext' <;> simp
  right_inv g := by
    apply Comma.hom_ext
    · have h : g.left ≫ biprod.snd = X.hom ≫ T.map g.right := g.w
      apply biprod.hom_ext <;> simp [h]
    · simp

def adjunction : total T ⊣ cofree T :=
  Adjunction.mkOfHomEquiv {
    homEquiv := pair T
    homEquiv_naturality_left_symm := by
      intro X Y V f g
      dsimp [pair, total]
      apply biprod.hom_ext' <;> simp
    homEquiv_naturality_right := by
      intro X V W f g
      apply Comma.hom_ext
      · dsimp [pair, cofree]
        apply biprod.hom_ext <;> simp
      · simp [pair, cofree] }

omit [T.Additive] in
theorem unit_mono (X : A) : Mono ((adjunction T).unit.app X) := by infer_instance

end Gluing
end CatLib.Endomorphisms
