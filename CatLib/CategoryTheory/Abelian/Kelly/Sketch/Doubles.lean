/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:47:17 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Sketch.Generators


/-! # Linearity of cocones on the category of elements

For each object we only need maps to and from some object behaving
like two independent summands. No biproduct between distinct objects
is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Sketch
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
variable {k : Type u} [CommRing k]
  {X : Type u} [SmallCategory X] [Preadditive X] [Linear k X]
  {P : Type w} [Category.{u} P] [Preadditive P] [Linear k P]
  {E : Type v} [Category.{u} E] [Preadditive E] [Linear k E]

/-- Two disjoint copies of each object fit in a single object. -/
def Doubles (X : Type u) [SmallCategory X] [Preadditive X] : Prop :=
  ∀ A : X, ∃ (B : X) (i j : A ⟶ B) (p q : B ⟶ A),
    i ≫ p = 𝟙 _ ∧ i ≫ q = 0 ∧ j ≫ p = 0 ∧ j ≫ q = 𝟙 _

variable {F : X ⥤ P} {G : X ⥤ E} {M : P}
  (s : Cocone (CostructuredArrow.proj F M ⋙ G))

def leg (A : X) (a : F.obj A ⟶ M) : G.obj A ⟶ s.pt :=
  s.ι.app (CostructuredArrow.mk a)

omit [Preadditive X] [Preadditive P] [Preadditive E] in
theorem leg_nat {A B : X} (f : A ⟶ B) (b : F.obj B ⟶ M) :
    leg s A (F.map f ≫ b) = G.map f ≫ leg s B b :=
  (s.w (CostructuredArrow.homMk f :
    CostructuredArrow.mk (F.map f ≫ b) ⟶ CostructuredArrow.mk b)).symm

variable [F.Additive] [G.Additive]

theorem leg_add (h : Doubles X) (A : X) (a b : F.obj A ⟶ M) :
    leg s A (a + b) = leg s A a + leg s A b := by
  obtain ⟨B,i,j,p,q,hip,hiq,hjp,hjq⟩ := h A
  let t := F.map p ≫ a + F.map q ≫ b
  have hi : F.map i ≫ t = a := by
    dsimp only [t]
    rw [Preadditive.comp_add,← F.map_comp_assoc,← F.map_comp_assoc,hip,hiq,
      F.map_id,F.map_zero,id_comp,zero_comp,add_zero]
  have hj : F.map j ≫ t = b := by
    dsimp only [t]
    rw [Preadditive.comp_add,← F.map_comp_assoc,← F.map_comp_assoc,hjp,hjq,
      F.map_id,F.map_zero,id_comp,zero_comp,zero_add]
  have e := leg_nat s (i+j) t
  rw [F.map_add,Preadditive.add_comp,hi,hj,G.map_add,Preadditive.add_comp,
    ← leg_nat,← leg_nat,hi,hj] at e
  exact e

variable (k) [F.Linear k] [G.Linear k]

def linearLeg (h : Doubles X) (A : X) : (F.obj A ⟶ M) →ₗ[k] (G.obj A ⟶ s.pt) where
  toFun := leg s A
  map_add' := leg_add s h A
  map_smul' r a := by
    have e := leg_nat s (r • 𝟙 A) a
    rw [F.map_smul,G.map_smul,F.map_id,G.map_id,Linear.smul_comp,
      Linear.smul_comp,id_comp,id_comp] at e
    exact e

end CatLib.Kelly.Sketch
