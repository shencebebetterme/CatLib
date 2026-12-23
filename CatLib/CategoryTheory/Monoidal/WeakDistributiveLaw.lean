/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 00:54:41 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Prebimonoidal
public import Mathlib.CategoryTheory.Monoidal.Mon

/-! # Preservation of weak distributive laws -/

@[expose] public section
namespace CatLib.WeakDistributiveLaw
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D]

open scoped MonObj
open StringDiagram StringDiagram.Boundary StringDiagram.Diagram
variable {A B : C} [MonObj A] [MonObj B]

/-- McCurdy–Street (2.7), (2.8) and the common idempotent equation (2.10). -/
structure IsLaw (y : A ⊗ B ⟶ B ⊗ A) : Prop where
  left : μ[A] ▷ B ≫ y = (α_ A A B).hom ≫ A ◁ y ≫ (α_ A B A).inv ≫
    y ▷ A ≫ (α_ B A A).hom ≫ B ◁ μ[A]
  right : A ◁ μ[B] ≫ y = (α_ A B B).inv ≫ y ▷ B ≫ (α_ B A B).hom ≫
    B ◁ y ≫ (α_ B B A).inv ≫ μ[B] ▷ A
  unit : (λ_ B).inv ▷ A ≫ η[A] ▷ B ▷ A ≫ y ▷ A ≫ (α_ B A A).hom ≫ B ◁ μ[A] =
    B ◁ (ρ_ A).inv ≫ B ◁ A ◁ η[B] ≫ B ◁ y ≫ (α_ B B A).inv ≫ μ[B] ▷ A

variable (F : C ⥤ D) [F.LaxMonoidal] [F.OplaxMonoidal] [IsSeparableFrobenius F]

/-- Corollary 3.5 with the canonical monoid structures on FA and FB. -/
theorem IsLaw.map {y : A ⊗ B ⟶ B ⊗ A} (h : IsLaw y) :
    let := F.monObjObj A
    let := F.monObjObj B
    IsLaw (Prebimonoidal.conjugate F y) := by
  let a := wire A
  let b := wire B
  let t := box (a ⋆ᵇ b) (b ⋆ᵇ a)
  let m := box (a ⋆ᵇ a) a
  let n := box (b ⋆ᵇ b) b
  let := F.monObjObj A
  let := F.monObjObj B
  refine ⟨?_,?_,?_⟩
  · let l := before (.right .hole b) m t
    let r := after (.left b .hole) (reframe (.assoc _ _ _) (.assoc _ _ _) (backward t t)) m
    have hl : l.Connected := Glued.before (.wire _) (.box ..) (.box ..)
    have hr : r.Connected := Glued.after (.pair (.wire _) (.wire _))
      (.reframe _ _ (.backward (.wire _) (.box ..) (.box ..))) (.box ..)
    have p := hl.preserved id F (show l.Label id from (μ[A],y))
    have q := hr.preserved id F (show r.Label id from ((y,y),μ[A]))
    simp only [l,r,m,t,a,b,value,transport,Frame.plug,Frame.place,Move.iso,
      Boundary.conjugate,obj,join,Boundary.split,Function.comp_apply,id_eq,
      tensorHom_id,id_whiskerRight,
      Category.id_comp,Category.comp_id,Category.assoc] at p q
    rw [h.left] at p
    exact p.trans q.symm
  · let l := before (.left a .hole) n t
    let r := after (.right .hole a)
      (reframe (Move.assoc _ _ _).symm (Move.assoc _ _ _).symm (forward t t)) n
    have hl : l.Connected := Glued.before (.wire _) (.box ..) (.box ..)
    have hr : r.Connected := Glued.after (.pair (.wire _) (.wire _))
      (.reframe _ _ (.forward (.wire _) (.box ..) (.box ..))) (.box ..)
    have p := hl.preserved id F (show l.Label id from (μ[B],y))
    have q := hr.preserved id F (show r.Label id from ((y,y),μ[B]))
    simp only [l,r,n,t,a,b,value,transport,Frame.plug,Frame.place,Move.iso,
      Boundary.conjugate,obj,join,Boundary.split,Function.comp_apply,id_eq,
      Iso.symm_hom,tensorHom_id,id_tensorHom,id_whiskerRight,
      Category.id_comp,Category.comp_id,Category.assoc] at p q
    rw [h.right] at p
    exact p.trans q.symm
  · let l := reframe (.pair (Move.left b).symm (.refl a)) (.refl _)
      (before (.right (.right .hole b) a) (box .empty a) (forward t m))
    let r := reframe (.pair (.refl b) (Move.right a).symm) (.refl _)
      (before (.left b (.left a .hole)) (box .empty b) (backward t n))
    have hl : l.Connected := Glued.reframe _ _
      (.before (.wire _) (.box ..) (.forward (.wire _) (.box ..) (.box ..)))
    have hr : r.Connected := Glued.reframe _ _
      (.before (.wire _) (.box ..) (.backward (.wire _) (.box ..) (.box ..)))
    have p := hl.preserved id F (show l.Label id from (η[A],(y,μ[A])))
    have q := hr.preserved id F (show r.Label id from (η[B],(y,μ[B])))
    simp only [l,r,m,n,t,a,b,tensorIso_hom,value,transport,Frame.plug,Frame.place,Move.iso,
      Boundary.conjugate,obj,join,Boundary.split,Function.comp_apply,id_eq,Iso.refl_hom,
      Iso.symm_hom,tensorHom_id,id_tensorHom,id_whiskerRight,
      Category.id_comp,Category.comp_id] at p q
    rw [h.unit] at p
    exact p.trans q.symm

end CatLib.WeakDistributiveLaw
