/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 21:57:58 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.Coherence

/-! # Restricting a comparison to a common summand -/

@[expose] public section
noncomputable section
namespace CatLib.TensorLink
open CategoryTheory MonoidalCategory Category Limits SumGenerators
open ChannelComparison.Labels
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D}
    {X A B : C} {Y A' B' : D}

def Intertwines (u : F.obj A ≅ A') (v : F.obj B ≅ B') (f : A ⟶ B) (g : A' ⟶ B') :=
  F.map f ≫ v.hom = u.hom ≫ g

namespace Intertwines
variable {u : F.obj A ≅ A'} {v : F.obj B ≅ B'} {w : F.obj X ≅ Y}
    {f : A ⟶ B} {g : A' ⟶ B'}

theorem comp {a : B ⟶ X} {b : B' ⟶ Y} (h : Intertwines u v f g)
    (e : Intertwines v w a b) : Intertwines u w (f ≫ a) (g ≫ b) := by
  unfold Intertwines at *
  rw [F.map_comp,assoc,e,← assoc,h,assoc]

theorem inv {a : A ≅ B} {b : A' ≅ B'} (h : Intertwines u v a.hom b.hom) :
    Intertwines v u a.inv b.inv := by
  unfold Intertwines at *
  apply (cancel_epi (F.map a.hom)).mp
  rw [← F.map_comp_assoc,a.hom_inv_id,F.map_id,id_comp,← assoc,h,assoc,b.hom_inv_id,comp_id]

theorem restrict (d : Retract A B) (d' : Retract A' B')
    (h : Intertwines v v (d.r ≫ d.i) (d'.r ≫ d'.i)) :
    ∃ e : F.obj A ≅ A', Intertwines e v d.i d'.i ∧ Intertwines v e d.r d'.r := by
  have inv : (d'.r ≫ d'.i) ≫ v.inv = v.inv ≫ F.map (d.r ≫ d.i) := by
    rw [Iso.eq_inv_comp,← assoc,Iso.comp_inv_eq,h]
  unfold Intertwines at *
  refine ⟨⟨F.map d.i ≫ v.hom ≫ d'.r,d'.i ≫ v.inv ≫ F.map d.r,?_,?_⟩,?_,?_⟩
  · simp only [assoc]
    rw [reassoc_of% inv,v.hom_inv_id_assoc,← F.map_comp,← F.map_comp,
      assoc,d.retract_assoc,d.retract,F.map_id]
  · simp only [assoc]
    rw [← F.map_comp_assoc,reassoc_of% h,v.inv_hom_id_assoc,d'.retract_assoc,d'.retract]
  · dsimp only
    rw [assoc,assoc,← h,← F.map_comp_assoc,d.retract_assoc]
  dsimp only
  rw [← F.map_comp_assoc,reassoc_of% h,d'.retract,comp_id]

end Intertwines

variable [MonoidalCategory C] [MonoidalCategory D]

def push (d : Retract A B) (X : C) : Retract (A ⊗ X) (B ⊗ X) where
  i := d.i ▷ X
  r := d.r ▷ X
  retract := by rw [← comp_whiskerRight,d.retract,id_whiskerRight]

def insert (d : Retract (𝟙_ C) X) : Retract X (X ⊗ X) where
  i := (λ_ X).inv ≫ d.i ▷ X
  r := d.r ▷ X ≫ (λ_ X).hom
  retract := by rw [assoc,← comp_whiskerRight_assoc,d.retract,id_whiskerRight,id_comp,
    Iso.inv_hom_id]

theorem insert_proj (d : Retract (𝟙_ C) X) :
    (insert d).r ≫ (insert d).i = (d.r ≫ d.i) ▷ X := by
  simp [insert,comp_whiskerRight]

end CatLib.TensorLink
