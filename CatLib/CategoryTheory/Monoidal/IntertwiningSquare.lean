/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:00:04 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.FactorTransport

/-! # Intertwining squares for transport through a tensor factor -/

@[expose] public section
noncomputable section
namespace CatLib.FactorTransport
open CategoryTheory MonoidalCategory Category
set_option maxHeartbeats 1200000
variable {C : Type*} [Category* C] [MonoidalCategory C]
  {X Y Z T U V W M L N A B D E F H K Q R S : C}
open FactorTrees
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- A square between two ways of passing through X. Both input and output can vary. -/
def Intertwines (s : A ⊗ X ≅ X ⊗ U) (t : B ⊗ X ≅ X ⊗ V) (f : A ⟶ B) (g : U ⟶ V) : Prop :=
  f ▷ X ≫ t.hom = s.hom ≫ X ◁ g

namespace Intertwines
variable {s : A ⊗ X ≅ X ⊗ U} {t : B ⊗ X ≅ X ⊗ V} {v : D ⊗ X ≅ X ⊗ W}
  {f : A ⟶ B} {g : U ⟶ V}

theorem determined [(tensorRight X).Faithful] {f' : A ⟶ B} {g' : U ⟶ V}
    (h : Intertwines s t f g) (k : Intertwines s t f' g') (e : g = g') : f = f' := by
  subst g'
  apply (tensorRight X).map_injective
  exact (cancel_mono t.hom).mp (Eq.trans h (Eq.symm k))

theorem refl (s : A ⊗ X ≅ X ⊗ U) : Intertwines s s (𝟙 _) (𝟙 _) := by simp [Intertwines]

theorem comp {p : B ⟶ D} {q : V ⟶ W} (h : Intertwines s t f g) (k : Intertwines t v p q) :
    Intertwines s v (f ≫ p) (g ≫ q) := by
  unfold Intertwines at *
  rw [comp_whiskerRight,assoc,k,← assoc,h,assoc,whiskerLeft_comp]

theorem whiskerL (v : D ⊗ X ≅ X ⊗ W) (h : Intertwines s t f g) :
    Intertwines (stack v s) (stack v t) (D ◁ f) (W ◁ g) := by
  unfold Intertwines at *
  dsimp only [stack,FactorTrees.insert,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,
    whiskerRightIso_hom,Iso.refl_hom]
  calc
    _ = 𝟙 _ ⊗≫ D ◁ (f ▷ X ≫ t.hom) ⊗≫ v.hom ▷ V ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ D ◁ s.hom ⊗≫ ((D ⊗ X) ◁ g ≫ v.hom ▷ V) ⊗≫ 𝟙 _ := by rw [h]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

theorem whiskerR (h : Intertwines s t f g) (v : D ⊗ X ≅ X ⊗ W) :
    Intertwines (stack s v) (stack t v) (f ▷ D) (g ▷ W) := by
  unfold Intertwines at *
  dsimp only [stack,FactorTrees.insert,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,
    whiskerRightIso_hom,Iso.refl_hom]
  calc
    _ = 𝟙 _ ⊗≫ (f ▷ (D ⊗ X) ≫ B ◁ v.hom) ⊗≫ t.hom ▷ W ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ A ◁ v.hom ⊗≫ (f ▷ X ≫ t.hom) ▷ W ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
    _ = _ := by rw [h]; monoidal

theorem tensor {w : E ⊗ X ≅ X ⊗ R} {p : D ⟶ E} {q : W ⟶ R}
    (h : Intertwines s t f g) (k : Intertwines v w p q) :
    Intertwines (stack s v) (stack t w) (f ⊗ₘ p) (g ⊗ₘ q) := by
  rw [tensorHom_def,tensorHom_def g q]
  exact (h.whiskerR v).comp (k.whiskerL t)

theorem associator (s : A ⊗ X ≅ X ⊗ U) (t : B ⊗ X ≅ X ⊗ V) (v : D ⊗ X ≅ X ⊗ W) :
    Intertwines (stack (stack s t) v) (stack s (stack t v)) (α_ A B D).hom (α_ U V W).hom := by
  dsimp only [Intertwines,stack,FactorTrees.insert,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,
    whiskerRightIso_hom,Iso.refl_hom]
  monoidal

def unit (X : C) : (𝟙_ C) ⊗ X ≅ X ⊗ 𝟙_ C := λ_ X ≪≫ (ρ_ X).symm

theorem left_unit (s : A ⊗ X ≅ X ⊗ U) :
    Intertwines s (stack (unit X) s) (λ_ A).inv (λ_ U).inv := by
  dsimp only [Intertwines,stack,unit,FactorTrees.insert,Iso.trans_hom,Iso.symm_hom,
    whiskerLeftIso_hom,whiskerRightIso_hom,Iso.refl_hom]
  monoidal

theorem right_unit (s : A ⊗ X ≅ X ⊗ U) :
    Intertwines s (stack s (unit X)) (ρ_ A).inv (ρ_ U).inv := by
  dsimp only [Intertwines,stack,unit,FactorTrees.insert,Iso.trans_hom,Iso.symm_hom,
    whiskerLeftIso_hom,whiskerRightIso_hom,Iso.refl_hom]
  monoidal

end Intertwines

end CatLib.FactorTransport
