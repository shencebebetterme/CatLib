/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 21:58:40 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.Restriction
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Recognition via the endomorphisms of three tensor powers -/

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
variable (k : Type) [Field k]
    {C D : Type*} [Category.{0} C] [FusionCategory k C]
    [Category.{0} D] [FusionCategory k D] {F : C ⥤ D} {X : C} {Y : D}

variable [BraidedCategory C] [BraidedCategory D]
open BraidedCategory

def rotate {A : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A] (X : A) :=
  β_ (X ⊗ X) X ≪≫ (α_ X X X).symm

/-- The lower two powers need only maps into the comparison tower.
Bijectivity on the third power, compatibility with strand addition,
and the specified projection and braids suffice. -/
structure Blocks (X : C) (Y : D) where
  one : (X ⟶ X) → (Y ⟶ Y)
  two : (X ⊗ X ⟶ X ⊗ X) → (Y ⊗ Y ⟶ Y ⊗ Y)
  three : ((X ⊗ X) ⊗ X ⟶ (X ⊗ X) ⊗ X) ≃ₗ[k] ((Y ⊗ Y) ⊗ Y ⟶ (Y ⊗ Y) ⊗ Y)
  id : three (𝟙 _) = 𝟙 _
  comp : ∀ f g, three (f ≫ g) = three f ≫ three g
  up : ∀ f, two (f ▷ X) = one f ▷ Y
  up₂ : ∀ f, three (f ▷ X) = two f ▷ Y
  unit : Retract (𝟙_ C) X
  unit' : Retract (𝟙_ D) Y
  projection : one (unit.r ≫ unit.i) = unit'.r ≫ unit'.i
  beta : two (β_ X X).hom = (β_ Y Y).hom
  shift : three (rotate X).hom = (rotate Y).hom

namespace Blocks
variable {k} (s : Blocks k X Y)

theorem front (d : Retract (𝟙_ C) X) (f : X ⊗ X ⟶ X ⊗ X) :
    (push (insert d) X).i ≫ (rotate X).inv ≫ f ▷ X ≫ (rotate X).hom ≫
      (push (insert d) X).r = f := by
  simp only [rotate,Iso.trans_inv,Iso.trans_hom,Iso.symm_hom,Iso.symm_inv,assoc,
    braiding_naturality_left_assoc,Iso.inv_hom_id_assoc,push,insert,comp_whiskerRight]
  have h : (d.i ▷ (X ⊗ X)) ≫ X ◁ f ≫ d.r ▷ (X ⊗ X) = (𝟙_ C) ◁ f := by
    rw [← whisker_exchange_assoc,← comp_whiskerRight,d.retract,id_whiskerRight,comp_id]
  calc
    _ = (λ_ (X ⊗ X)).inv ≫ (d.i ▷ (X ⊗ X) ≫ X ◁ f ≫ d.r ▷ (X ⊗ X)) ≫
        (λ_ (X ⊗ X)).hom := by monoidal
    _ = _ := by rw [h,leftUnitor_naturality, Iso.inv_hom_id_assoc]

theorem second {v : F.obj ((X ⊗ X) ⊗ X) ≅ (Y ⊗ Y) ⊗ Y}
    (h : ∀ f, Intertwines v v f (s.three f)) :
    ∃ w : F.obj (X ⊗ X) ≅ Y ⊗ Y,
      Intertwines w v ((insert s.unit).i ▷ X) ((insert s.unit').i ▷ Y) ∧
      ∀ f, Intertwines w w f (s.two f) := by
  let d := insert s.unit
  let e := insert s.unit'
  have proj : Intertwines v v ((push d X).r ≫ (push d X).i) ((push e Y).r ≫ (push e Y).i) := by
    simp only [push,d,e,← comp_whiskerRight,insert_proj]
    simpa only [s.up₂,s.up,s.projection] using h (((s.unit.r ≫ s.unit.i) ▷ X) ▷ X)
  obtain ⟨w,l,r⟩ := Intertwines.restrict _ _ proj
  refine ⟨w,?_,?_⟩
  · exact l
  intro f
  have shift := h (rotate X).hom
  rw [s.shift] at shift
  have eq := l.comp (shift.inv.comp ((h (f ▷ X)).comp (shift.comp r)))
  rw [s.up₂,front,front] at eq
  exact eq

omit [BraidedCategory C] in
theorem small_front (d : Retract (𝟙_ C) X) (f : X ⟶ X) :
    (insert d).i ≫ X ◁ f ≫ (insert d).r = f := by
  simp only [insert,assoc,← whisker_exchange_assoc,← comp_whiskerRight_assoc,d.retract,
    id_whiskerRight,id_comp,leftUnitor_naturality,Iso.inv_hom_id_assoc]

theorem natural {Z : C} (f : X ⟶ Z) :
    (β_ X X).inv ≫ f ▷ X ≫ (β_ Z X).hom = X ◁ f := by
  rw [braiding_naturality_left,Iso.inv_hom_id_assoc]

theorem shifted (f : X ⟶ X ⊗ X) :
    (β_ X X).inv ≫ f ▷ X ≫ (rotate X).hom = X ◁ f ≫ (α_ X X X).inv := by
  simp only [rotate,Iso.trans_hom,Iso.symm_hom,braiding_naturality_left_assoc,
    Iso.inv_hom_id_assoc]

theorem triple {v : F.obj ((X ⊗ X) ⊗ X) ≅ (Y ⊗ Y) ⊗ Y}
    (h : ∀ f, Intertwines v v f (s.three f)) :
    Nonempty (Triple F X Y) ∧ Nonempty (𝟙_ D ≅ F.obj (𝟙_ C)) := by
  obtain ⟨w,j,e⟩ := s.second h
  have β := e (β_ X X).hom
  rw [s.beta] at β
  have shift := h (rotate X).hom
  rw [s.shift] at shift
  have proj : Intertwines w w ((insert s.unit).r ≫ (insert s.unit).i)
      ((insert s.unit').r ≫ (insert s.unit').i) := by
    simpa only [insert_proj,s.up,s.projection] using e ((insert s.unit).r ≫ (insert s.unit).i)
  obtain ⟨u,i,l⟩ := Intertwines.restrict _ _ proj
  have endos (f : X ⟶ X) : Intertwines u u f (s.one f) ∧
      Intertwines w w (f ▷ X) (s.one f ▷ Y) ∧ Intertwines w w (X ◁ f) (Y ◁ s.one f) := by
    have b := e (f ▷ X)
    rw [s.up] at b
    have c := β.inv.comp (b.comp β)
    rw [natural,natural] at c
    exact ⟨by simpa only [small_front] using i.comp (c.comp l),b,c⟩
  have p := (endos (s.unit.r ≫ s.unit.i)).1
  rw [s.projection] at p
  obtain ⟨unit,_⟩ := Intertwines.restrict _ _ p
  refine ⟨⟨⟨u,w,v,β,fun f => ⟨s.one f,endos f⟩,?_⟩⟩,⟨unit.symm⟩⟩
  intro f
  let a := (insert s.unit).r ≫ f
  have a₁ := i.comp (e a)
  have a₂ := j.comp (h (a ▷ X))
  have r : (insert s.unit).i ≫ a = f := (insert s.unit).retract_assoc f
  rw [r] at a₁
  rw [s.up₂,← comp_whiskerRight,← comp_whiskerRight,r] at a₂
  have a₃ := β.inv.comp (a₂.comp shift)
  rw [shifted,shifted] at a₃
  exact ⟨_,a₁,a₂,a₃⟩

omit [BraidedCategory C] in
theorem covers_cube (c : Covers X) (d : Retract (𝟙_ C) X) : Covers ((X ⊗ X) ⊗ X) := by
  intro i
  obtain ⟨r⟩ := c i
  exact ⟨(r.trans (insert d)).trans (push (insert d) X)⟩

attribute [local instance] Abelian.hasFiniteBiproducts

include s in
theorem braided [IsAlgClosed k] (l : Covers X) (r : Covers Y) :
    ∃ F : C ≌ D, F.functor.Linear k ∧ Nonempty F.functor.Braided := by
  have a := (covers_cube l s.unit).generator (k:=k)
  have b := (covers_cube r s.unit').generator (k:=k)
  obtain ⟨F,fa,fl,v,h⟩ := a.equivalence b s.three s.id s.comp
  obtain ⟨⟨T⟩,⟨e⟩⟩ := s.triple (F:=F.functor) (v:=v) h
  exact ⟨F,fl,T.braided (k:=k) l e⟩

end Blocks
end CatLib.TensorLink
