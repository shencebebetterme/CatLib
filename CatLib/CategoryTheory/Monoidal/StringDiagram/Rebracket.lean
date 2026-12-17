/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 06:58:53 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.Boundary

/-! # Coherence moves on a diagram boundary -/

@[expose] public section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe u v w v' w'
variable {I : Type u} {C : Type v} [Category.{w} C] [MonoidalCategory C]
    {D : Type v'} [Category.{w'} D] [MonoidalCategory D]
    (c : I → C) (F : C ⥤ D) [F.LaxMonoidal] [F.OplaxMonoidal]
open Boundary

/-- Rebracketings can also insert or remove empty words. -/
inductive Move (I : Type u) : Boundary I → Boundary I → Type u
  | refl (a) : Move I a a
  | assoc (x y z) : Move I ((x ⋆ᵇ y) ⋆ᵇ z) (x ⋆ᵇ y ⋆ᵇ z)
  | left (x) : Move I (.empty ⋆ᵇ x) x
  | right (x) : Move I (x ⋆ᵇ .empty) x
  | symm {x y} : Move I x y → Move I y x
  | trans {x y z} : Move I x y → Move I y z → Move I x z
  | pair {x y a b} : Move I x y → Move I a b → Move I (x ⋆ᵇ a) (y ⋆ᵇ b)

namespace Move
variable {x y : Boundary I}

def iso : {a b : Boundary I} → Move I a b → (a.obj c ≅ b.obj c)
  | _,_,refl _ => Iso.refl _
  | _,_,assoc _ _ _ => α_ _ _ _
  | _,_,left _ => λ_ _
  | _,_,right _ => ρ_ _
  | _,_,symm t => (iso t).symm
  | _,_,trans t u => iso t ≪≫ iso u
  | _,_,pair t u => iso t ⊗ᵢ iso u

theorem width (e : Move I x y) : x.width = y.width := by
  induction e <;> simp_all [Boundary.width,Nat.add_assoc]

omit [F.OplaxMonoidal] in
@[reassoc]
theorem join_hom (e : Move I x y) : x.join c F ≫ F.map (e.iso c).hom =
    (e.iso (F.obj ∘ c)).hom ≫ y.join c F := by
  induction e with
  | refl => simp [iso]
  | symm e h =>
    rw [iso,iso,Iso.symm_hom,Iso.symm_hom,Iso.eq_inv_comp,← Category.assoc,← h,
      Category.assoc,← Functor.map_comp,Iso.hom_inv_id,Functor.map_id,Category.comp_id]
  | trans e f h k =>
    simp only [iso,Iso.trans_hom,Functor.map_comp,Category.assoc,← k]
    rw [← Category.assoc,h,Category.assoc]
  | pair e f h k =>
    simp only [iso,tensorIso_hom,join,obj,Category.assoc,← μ_natural,
      tensorHom_comp_tensorHom_assoc,h,k]
  | assoc x y z =>
    simp only [iso,join,obj,Category.assoc,← tensorHom_comp_whiskerRight_assoc,
      ← tensorHom_comp_whiskerLeft_assoc,Functor.LaxMonoidal.associativity,
      associator_naturality_assoc]
  | left x =>
    simp only [iso,join,obj,tensorHom_def',Category.assoc,← Functor.LaxMonoidal.left_unitality,
      leftUnitor_naturality]
  | right x =>
    simp only [iso,join,obj,tensorHom_def,Category.assoc,← Functor.LaxMonoidal.right_unitality,
      rightUnitor_naturality]

omit [F.LaxMonoidal] in
@[reassoc]
theorem split_hom (e : Move I x y) : F.map (e.iso c).hom ≫ y.split c F =
    x.split c F ≫ (e.iso (F.obj ∘ c)).hom := by
  induction e with
  | refl => simp [iso]
  | symm e h =>
    rw [iso,iso,Iso.symm_hom,Iso.symm_hom,Iso.eq_comp_inv,Category.assoc,← h,
      ← Category.assoc,← Functor.map_comp,Iso.inv_hom_id,Functor.map_id,Category.id_comp]
  | trans e f h k =>
    simp only [iso,Iso.trans_hom,Functor.map_comp,Category.assoc,k]
    rw [← Category.assoc,h,Category.assoc]
  | pair e f h k =>
    simp only [iso,tensorIso_hom,split,obj,Category.assoc,← δ_natural_assoc,
      tensorHom_comp_tensorHom,h,k]
  | assoc x y z =>
    simp only [iso,split,obj,Category.assoc,← whiskerRight_comp_tensorHom,
      ← whiskerLeft_comp_tensorHom,← Functor.OplaxMonoidal.associativity_assoc,
      associator_naturality]
  | left x =>
    simp only [iso,split,obj,tensorHom_def,Category.assoc,
      leftUnitor_naturality]
    rw [← Category.assoc,← Category.assoc,Category.assoc (δ _ _ _),Functor.OplaxMonoidal.left_unitality_hom]
  | right x =>
    simp only [iso,split,obj,tensorHom_def',Category.assoc,
      rightUnitor_naturality]
    rw [← Category.assoc,← Category.assoc,Category.assoc (δ _ _ _),Functor.OplaxMonoidal.right_unitality_hom]

end Move
end CatLib.StringDiagram
