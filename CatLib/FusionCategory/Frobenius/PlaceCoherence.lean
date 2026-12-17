/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:35:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CarryBraid

/-! # Coherence for placements in a braid power -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Alexander
open CategoryTheory MonoidalCategory BraidedCategory BraidPadding ArtinBraid
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {C : Type*} [Category* C] [MonoidalCategory C] {T : C}

variable {P : Slots T} {m n : ℕ} {A B D E : Word C} [BraidedCategory C]

def Tracked (P : Slots T) (A B : Word C) (e : A.obj ≅ B.obj) : Prop :=
  Carries P A B e.hom ∧ Carries P B A e.inv

namespace Tracked
variable {e : A.obj ≅ B.obj}

theorem refl (P : Slots T) (A : Word C) : Tracked P A A (Iso.refl _) :=
  ⟨Carries.identity P A,Carries.identity P A⟩

theorem symm (h : Tracked P A B e) : Tracked P B A e.symm := ⟨h.2,h.1⟩

theorem trans {f : B.obj ≅ D.obj} (h : Tracked P A B e) (l : Tracked P B D f) :
    Tracked P A D (e ≪≫ f) := ⟨Carries.comp h.1 l.1,Carries.comp l.2 h.2⟩

theorem tensor {f : D.obj ≅ E.obj} (h : Tracked P A B e) (l : Tracked P D E f) :
    Tracked P (.pair A D) (.pair B E) (e ⊗ᵢ f) := ⟨Carries.tensor h.1 l.1,Carries.tensor h.2 l.2⟩

variable (P A B D)

theorem assoc : Tracked P (.pair (.pair A B) D) (.pair A (.pair B D)) (α_ _ _ _) := by
  constructor
  · intro m n j hj
    cases hj with
    | pair ha hd =>
      cases hd with
      | pair hb hd =>
        refine ⟨_,(ha.pair hb).pair hd,1,?_⟩
        simp only [move,map_one,Aut.one_asIso,Iso.refl_hom,Category.comp_id,Word.obj]
        monoidal
  · intro m n j hj
    cases hj with
    | pair hab hd =>
      cases hab with
      | pair ha hb =>
        refine ⟨_,ha.pair (hb.pair hd),1,?_⟩
        simp only [move,map_one,Aut.one_asIso,Iso.refl_hom,Category.comp_id,Word.obj]
        monoidal

theorem left : Tracked P (.pair .nil A) A (λ_ _) := by
  constructor
  · intro m n j hj
    refine ⟨_,(Place.nil m).pair hj,1,?_⟩
    simp only [move,map_one,Aut.one_asIso,Iso.refl_hom,Category.comp_id,Word.obj]
    monoidal
  · intro m n j hj
    cases hj with
    | pair hu ha =>
      cases hu
      refine ⟨_,ha,1,?_⟩
      simp only [move,map_one,Aut.one_asIso,Iso.refl_hom,Category.comp_id,Word.obj]
      monoidal

theorem right : Tracked P (.pair A .nil) A (ρ_ _) := by
  constructor
  · intro m n j hj
    refine ⟨_,hj.pair (.nil _),1,?_⟩
    simp only [move,map_one,Aut.one_asIso,Iso.refl_hom,Category.comp_id,Word.obj]
    monoidal
  · intro m n j hj
    cases hj with
    | pair ha hu =>
      cases hu
      refine ⟨_,ha,1,?_⟩
      simp only [move,map_one,Aut.one_asIso,Iso.refl_hom,Category.comp_id,Word.obj]
      monoidal

end Tracked

end CatLib.Frobenius.Alexander
