/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 21:58:40 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.UnitSlideTransport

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

/-- An isomorphism of the first three endomorphism algebras preserving
both tensor inclusions and the distinguished unit projection. -/
structure TensorBlocks (X : C) (Y : D) where
  one : (X ⟶ X) ≃ₗ[k] (Y ⟶ Y)
  two : (X ⊗ X ⟶ X ⊗ X) ≃ₗ[k] (Y ⊗ Y ⟶ Y ⊗ Y)
  three : ((X ⊗ X) ⊗ X ⟶ (X ⊗ X) ⊗ X) ≃ₗ[k] ((Y ⊗ Y) ⊗ Y ⟶ (Y ⊗ Y) ⊗ Y)
  id₁ : one (𝟙 _) = 𝟙 _
  id₂ : two (𝟙 _) = 𝟙 _
  id₃ : three (𝟙 _) = 𝟙 _
  comp₁ : ∀ f g, one (f ≫ g) = one f ≫ one g
  comp₂ : ∀ f g, two (f ≫ g) = two f ≫ two g
  comp₃ : ∀ f g, three (f ≫ g) = three f ≫ three g
  left₂ : ∀ f, two (X ◁ f) = Y ◁ one f
  right₂ : ∀ f, two (f ▷ X) = one f ▷ Y
  left₃ : ∀ g, three ((α_ X X X).hom ≫ X ◁ g ≫ (α_ X X X).inv) =
    (α_ Y Y Y).hom ≫ Y ◁ two g ≫ (α_ Y Y Y).inv
  right₃ : ∀ g, three (g ▷ X) = two g ▷ Y
  unit : Retract (𝟙_ C) X
  unit' : Retract (𝟙_ D) Y
  projection : one (unit.r ≫ unit.i) = unit'.r ≫ unit'.i

attribute [local instance] Abelian.hasFiniteBiproducts

section
variable {k}

theorem Blocks.covers_cube (c : Covers X) (d : Retract (𝟙_ C) X) :
    Covers ((X ⊗ X) ⊗ X) := by
  intro i
  obtain ⟨r⟩ := c i
  exact ⟨(r.trans (insert d)).trans (push (insert d) X)⟩

theorem Blocks.small_front (d : Retract (𝟙_ C) X) (f : X ⟶ X) :
    (insert d).i ≫ X ◁ f ≫ (insert d).r = f := by
  rw [UnitSlideCriteria.insert_r_natural, (insert d).retract_assoc]

private theorem front_last (d : Retract (𝟙_ C) X) (f : X ⊗ X ⟶ X ⊗ X) :
    (push (insert d) X).i ≫ onLastTwo f ≫ (push (insert d) X).r = f := by
  rw [UnitSlideCriteria.push_r_natural, (push (insert d) X).retract_assoc]

/-- Restrict the cube comparison to its leading unit corner. The last
two strands carry the full square algebra on this corner. -/
private theorem restrict_second (d : Retract (𝟙_ C) X) (d' : Retract (𝟙_ D) Y)
    (two : (X ⊗ X ⟶ X ⊗ X) → (Y ⊗ Y ⟶ Y ⊗ Y))
    {v : F.obj ((X ⊗ X) ⊗ X) ≅ (Y ⊗ Y) ⊗ Y}
    (proj : Intertwines v v (((d.r ≫ d.i) ▷ X) ▷ X) (((d'.r ≫ d'.i) ▷ Y) ▷ Y))
    (left₃ : ∀ f, Intertwines v v (onLastTwo f) (onLastTwo (two f))) :
    ∃ w : F.obj (X ⊗ X) ≅ Y ⊗ Y,
      Intertwines w v ((insert d).i ▷ X) ((insert d').i ▷ Y) ∧
      ∀ f, Intertwines w w f (two f) := by
  have p : Intertwines v v ((push (insert d) X).r ≫ (push (insert d) X).i)
      ((push (insert d') Y).r ≫ (push (insert d') Y).i) := by
    simpa only [push, ← comp_whiskerRight, insert_proj] using proj
  obtain ⟨w,l,r⟩ := Intertwines.restrict _ _ p
  exact ⟨w,l,fun f => by simpa only [front_last] using l.comp ((left₃ f).comp r)⟩

private theorem insert_comp (d : Retract (𝟙_ C) X) (a : X ⊗ X ⟶ X ⊗ X) :
    (X ◁ (insert d).i ≫ (α_ X X X).inv) ≫ onLastTwo a =
      X ◁ ((insert d).i ≫ a) ≫ (α_ X X X).inv := by
  simp only [onLastTwo, assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp]

/-- Every map from one copy to two extends to an endomorphism of the
square by projecting its first strand onto the unit. Both ways of
tensoring such maps follow from the two unit insertions in the cube. -/
private theorem assemble (d : Retract (𝟙_ C) X) (d' : Retract (𝟙_ D) Y)
    (one : (X ⟶ X) → (Y ⟶ Y)) (two : (X ⊗ X ⟶ X ⊗ X) → (Y ⊗ Y ⟶ Y ⊗ Y))
    {w : F.obj (X ⊗ X) ≅ Y ⊗ Y} {v : F.obj ((X ⊗ X) ⊗ X) ≅ (Y ⊗ Y) ⊗ Y}
    (projection : one (d.r ≫ d.i) = d'.r ≫ d'.i)
    (right₂ : ∀ f, two (f ▷ X) = one f ▷ Y)
    (j : Intertwines w v ((insert d).i ▷ X) ((insert d').i ▷ Y))
    (j' : Intertwines w v (X ◁ (insert d).i ≫ (α_ X X X).inv)
      (Y ◁ (insert d').i ≫ (α_ Y Y Y).inv))
    (e : ∀ f, Intertwines w w f (two f))
    (left₂ : ∀ f, Intertwines w w (X ◁ f) (Y ◁ one f))
    (right₃ : ∀ f, Intertwines v v (f ▷ X) (two f ▷ Y))
    (left₃ : ∀ f, Intertwines v v (onLastTwo f) (onLastTwo (two f))) :
    ∃ T : TensorTriple F X Y, T.two = w ∧ Nonempty (𝟙_ D ≅ F.obj (𝟙_ C)) := by
  have proj : Intertwines w w ((insert d).r ≫ (insert d).i)
      ((insert d').r ≫ (insert d').i) := by
    simpa only [insert_proj,right₂,projection] using e ((insert d).r ≫ (insert d).i)
  obtain ⟨u,i,l⟩ := Intertwines.restrict _ _ proj
  have endos (f : X ⟶ X) : Intertwines u u f (one f) ∧
      Intertwines w w (f ▷ X) (one f ▷ Y) ∧ Intertwines w w (X ◁ f) (Y ◁ one f) := by
    have b := e (f ▷ X)
    rw [right₂] at b
    exact ⟨by simpa only [Blocks.small_front] using i.comp ((left₂ f).comp l), b, left₂ f⟩
  have p := (endos (d.r ≫ d.i)).1
  rw [projection] at p
  obtain ⟨unit,_⟩ := Intertwines.restrict _ _ p
  refine ⟨⟨u,w,v,fun f => ⟨one f,endos f⟩,?_⟩,rfl,⟨unit.symm⟩⟩
  intro f
  let a := (insert d).r ≫ f
  have a₁ := i.comp (e a)
  have a₂ := j.comp (right₃ a)
  have a₃ := j'.comp (left₃ a)
  have r : (insert d).i ≫ a = f := (insert d).retract_assoc f
  rw [r] at a₁
  rw [← comp_whiskerRight,← comp_whiskerRight,r] at a₂
  rw [insert_comp,insert_comp,r] at a₃
  exact ⟨_,a₁,a₂,a₃⟩

namespace TensorBlocks
variable (b : TensorBlocks k X Y)

theorem second {v : F.obj ((X ⊗ X) ⊗ X) ≅ (Y ⊗ Y) ⊗ Y}
    (h : ∀ f, Intertwines v v f (b.three f)) :
    ∃ w : F.obj (X ⊗ X) ≅ Y ⊗ Y,
      Intertwines w v ((insert b.unit).i ▷ X) ((insert b.unit').i ▷ Y) ∧
      ∀ f, Intertwines w w f (b.two f) := by
  refine restrict_second b.unit b.unit' b.two ?_ ?_
  · simpa only [b.right₃,b.right₂,b.projection] using h (((b.unit.r ≫ b.unit.i) ▷ X) ▷ X)
  · exact fun f => by simpa only [onLastTwo, b.left₃] using h (onLastTwo f)

variable [IsAlgClosed k]
section
variable {S : D} [Simple S] (s : Retract S Y) (cover : Covers (S ⊗ S))
include s cover

theorem slide : b.two (unitSlide b.unit) = unitSlide b.unit' :=
  unitSlide_map k b.unit b.unit' s cover b.one b.two b.three b.one.surjective b.two.surjective
    b.comp₂ b.comp₃ b.left₂ b.right₂ b.left₃ b.right₃ b.projection

theorem triple {v : F.obj ((X ⊗ X) ⊗ X) ≅ (Y ⊗ Y) ⊗ Y}
    (h : ∀ f, Intertwines v v f (b.three f)) :
    Nonempty (TensorTriple F X Y) ∧ Nonempty (𝟙_ D ≅ F.obj (𝟙_ C)) := by
  obtain ⟨w,j,e⟩ := b.second h
  have eq := h (unitSlide b.unit ▷ X)
  rw [b.right₃,b.slide s cover] at eq
  have j' := j.comp eq
  rw [← comp_whiskerRight,← comp_whiskerRight,insert_unitSlide,insert_unitSlide,
    rightInsert_tensor,rightInsert_tensor] at j'
  obtain ⟨T,_,u⟩ := assemble b.unit b.unit' b.one b.two b.projection b.right₂ j j' e
    (fun f => by simpa only [b.left₂] using e (X ◁ f))
    (fun f => by simpa only [b.right₃] using h (f ▷ X))
    (fun f => by simpa only [onLastTwo, b.left₃] using h (onLastTwo f))
  exact ⟨⟨T⟩,u⟩

end

include b in
/-- A comparison of the three endomorphism algebras reconstructs a
linear monoidal equivalence carrying the chosen generator to the other.
The covering square in the target makes the unit slide intrinsic. -/
theorem monoidal (l : Covers X) (r : Covers Y) {S : D} [Simple S] (s : Retract S Y)
    (cover : Covers (S ⊗ S)) :
    ∃ F : C ≌ D, F.functor.Linear k ∧ Nonempty F.functor.Monoidal ∧
      Nonempty (F.functor.obj X ≅ Y) := by
  have a := (Blocks.covers_cube l b.unit).generator (k:=k)
  have c := (Blocks.covers_cube r b.unit').generator (k:=k)
  obtain ⟨F,fa,fl,v,h⟩ := a.equivalence c b.three b.id₃ b.comp₃
  obtain ⟨⟨T⟩,⟨e⟩⟩ := b.triple s cover (F:=F.functor) (v:=v) h
  exact ⟨F,fl,T.monoidal (k:=k) l e,⟨T.one⟩⟩

end TensorBlocks
end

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

private theorem rotated (f : X ⊗ X ⟶ X ⊗ X) :
    (rotate X).inv ≫ f ▷ X ≫ (rotate X).hom = onLastTwo f := by
  simp only [rotate,onLastTwo,Iso.trans_inv,Iso.trans_hom,Iso.symm_hom,Iso.symm_inv,assoc,
    braiding_naturality_left_assoc,Iso.inv_hom_id_assoc]

theorem front (d : Retract (𝟙_ C) X) (f : X ⊗ X ⟶ X ⊗ X) :
    (push (insert d) X).i ≫ (rotate X).inv ≫ f ▷ X ≫ (rotate X).hom ≫
      (push (insert d) X).r = f := by
  simpa only [← rotated, assoc] using front_last d f

private theorem on_last {v : F.obj ((X ⊗ X) ⊗ X) ≅ (Y ⊗ Y) ⊗ Y}
    (h : ∀ f, Intertwines v v f (s.three f)) (f : X ⊗ X ⟶ X ⊗ X) :
    Intertwines v v (onLastTwo f) (onLastTwo (s.two f)) := by
  have shift := h (rotate X).hom
  rw [s.shift] at shift
  have e := shift.inv.comp ((h (f ▷ X)).comp shift)
  rw [s.up₂, rotated, rotated] at e
  exact e

theorem second {v : F.obj ((X ⊗ X) ⊗ X) ≅ (Y ⊗ Y) ⊗ Y}
    (h : ∀ f, Intertwines v v f (s.three f)) :
    ∃ w : F.obj (X ⊗ X) ≅ Y ⊗ Y,
      Intertwines w v ((insert s.unit).i ▷ X) ((insert s.unit').i ▷ Y) ∧
      ∀ f, Intertwines w w f (s.two f) := by
  refine restrict_second s.unit s.unit' s.two ?_ (s.on_last h)
  simpa only [s.up₂,s.up,s.projection] using h (((s.unit.r ≫ s.unit.i) ▷ X) ▷ X)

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
  have j' := β.inv.comp (j.comp shift)
  rw [shifted,shifted] at j'
  have left₂ (f : X ⟶ X) : Intertwines w w (X ◁ f) (Y ◁ s.one f) := by
    have c := β.inv.comp ((e (f ▷ X)).comp β)
    rw [s.up,natural,natural] at c
    exact c
  obtain ⟨T,eT,u⟩ := assemble s.unit s.unit' s.one s.two s.projection s.up j j' e left₂
    (fun f => by simpa only [s.up₂] using h (f ▷ X)) (s.on_last h)
  exact ⟨⟨⟨T,by rw [eT]; exact β⟩⟩,u⟩

include s in
theorem braided_on [IsAlgClosed k] (l : Covers X) (r : Covers Y) :
    ∃ F : C ≌ D, F.functor.Linear k ∧ Nonempty F.functor.Braided ∧
      Nonempty (F.functor.obj X ≅ Y) := by
  have a := (covers_cube l s.unit).generator (k:=k)
  have b := (covers_cube r s.unit').generator (k:=k)
  obtain ⟨F,fa,fl,v,h⟩ := a.equivalence b s.three s.id s.comp
  obtain ⟨⟨T⟩,⟨e⟩⟩ := s.triple (F:=F.functor) (v:=v) h
  exact ⟨F,fl,T.braided (k:=k) l e,⟨T.one⟩⟩

include s in
theorem braided [IsAlgClosed k] (l : Covers X) (r : Covers Y) :
    ∃ F : C ≌ D, F.functor.Linear k ∧ Nonempty F.functor.Braided := by
  obtain ⟨F,l',m,_⟩ := s.braided_on l r
  exact ⟨F,l',m⟩

end Blocks
end CatLib.TensorLink
