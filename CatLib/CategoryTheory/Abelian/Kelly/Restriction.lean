/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:09:14 +08:00
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.Products.Basic


/-! # Right exact linear and separately right exact bilinear functors

López Franco, [Tensor products of finitely cocomplete and abelian
categories](https://arxiv.org/abs/1212.1545), (3). The target need
not be abelian.
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄
variable (k : Type u) [CommRing k]
  {C : Type u₁} {D : Type u₂} {A : Type u₃} {B : Type u₄}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} A] [Category.{v₄} B]
  [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
  [Preadditive A] [Preadditive B] [Linear k A] [Linear k B]

/-- Preservation of finite colimits is meant in the conical sense. -/
def rightExact (C : Type*) (D : Type*) [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D] :
    ObjectProperty (C ⥤ D) := fun F => PreservesFiniteColimits F ∧ F.Linear k

abbrev Rex (C : Type*) (D : Type*) [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D] :=
  (rightExact k C D).FullSubcategory

variable {k}

theorem comp {F : C ⥤ D} {G : D ⥤ A}
    (hF : rightExact k C D F) (hG : rightExact k D A G) : rightExact k C A (F ⋙ G) := by
  obtain ⟨_,_⟩ := hF
  obtain ⟨_,_⟩ := hG
  exact ⟨inferInstance,inferInstance⟩

theorem identity (k : Type u) [CommRing k] (C : Type*) [Category* C] [Preadditive C]
    [Linear k C] : rightExact k C C (𝟭 C) := ⟨inferInstance,inferInstance⟩

/-- Precomposition with a right exact functor. -/
def restrict (F : Rex k C D) (A : Type*) [Category* A] [Preadditive A] [Linear k A] :
    Rex k D A ⥤ Rex k C A :=
  (rightExact k C A).lift
    ((rightExact k D A).ι ⋙ (Functor.whiskeringLeft _ _ A).obj F.obj)
    fun G => comp (F := F.obj) (G := G.obj) F.property G.property

variable (k C D A)

/-- The two independent slice conditions. -/
def bilinear : ObjectProperty (C × D ⥤ A) := fun T =>
  (∀ Y : D, rightExact k C A (Prod.sectL C Y ⋙ T)) ∧
  (∀ X : C, rightExact k D A (Prod.sectR X D ⋙ T))

abbrev Birex := (bilinear k C D A).FullSubcategory

variable {k C D A}

theorem postcompose {T : C × D ⥤ A} {G : A ⥤ B}
    (hT : bilinear k C D A T) (hG : rightExact k A B G) : bilinear k C D B (T ⋙ G) :=
  ⟨fun Y => comp (F := Prod.sectL C Y ⋙ T) (G := G) (hT.1 Y) hG,
   fun X => comp (F := Prod.sectR X D ⋙ T) (G := G) (hT.2 X) hG⟩

/-- Actual precomposition with a separately right exact bilinear functor. -/
def precompose (T : Birex k C D A) (B : Type*) [Category* B] [Preadditive B] [Linear k B] :
    Rex k A B ⥤ Birex k C D B :=
  (bilinear k C D B).lift
    ((rightExact k A B).ι ⋙ (Functor.whiskeringLeft _ _ B).obj T.obj)
    fun G => postcompose (T := T.obj) (G := G.obj) T.property G.property

theorem ofIso {F G : C ⥤ D} (e : F ≅ G) (hF : rightExact k C D F) : rightExact k C D G := by
  obtain ⟨_,_⟩ := hF
  exact ⟨preservesFiniteColimits_of_natIso e, Functor.linear_of_iso k e⟩

end CatLib.Kelly
