/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 00:57:02 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.Connected

/-! # Transport of the two weak unit and counit equations -/

@[expose] public section
namespace CatLib.WeakBimonoid
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open StringDiagram StringDiagram.Boundary StringDiagram.Diagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

variable {A : C}

/-- The counit law in (2.12), parameterized by the middle splitting. -/
def WeakCounit (m : A ⊗ A ⟶ A) (cap : A ⊗ A ⟶ 𝟙_ C) (d : A ⟶ A ⊗ A) : Prop :=
  m ▷ A ≫ cap = (A ◁ d ≫ (α_ A A A).inv ≫ cap ▷ A) ▷ A ≫
    (α_ (𝟙_ C) A A).hom ≫ (𝟙_ C) ◁ cap ≫ (λ_ (𝟙_ C)).hom

/-- The unit law in (2.13), parameterized by the middle multiplication. -/
def WeakUnit (d : A ⟶ A ⊗ A) (cup : 𝟙_ C ⟶ A ⊗ A) (m : A ⊗ A ⟶ A) : Prop :=
  cup ≫ d ▷ A = (λ_ (𝟙_ C)).inv ≫ (𝟙_ C) ◁ cup ≫ (α_ (𝟙_ C) A A).inv ≫
    (cup ▷ A ≫ (α_ A A A).hom ≫ A ◁ m) ▷ A

variable (F : C ⥤ D) [F.LaxMonoidal] [F.OplaxMonoidal] [IsFrobeniusMonoidal F]
    {m : A ⊗ A ⟶ A} {d : A ⟶ A ⊗ A}

theorem WeakCounit.map {cap : A ⊗ A ⟶ 𝟙_ C} (h : WeakCounit m cap d) :
    WeakCounit (μ F A A ≫ F.map m) (μ F A A ≫ F.map cap ≫ η F) (F.map d ≫ δ F A A) := by
  let a := wire A
  let c := box (a ⋆ᵇ a) .empty
  let l := before (.right .hole a) (box (a ⋆ᵇ a) a) c
  let r := reframe (.refl _) (.left .empty) (forward (backward (box a (a ⋆ᵇ a)) c) c)
  have hl : l.Tree := Glued.before ⟨_,rfl⟩ (.box ..) (.box ..)
  have hr : r.Tree := Glued.reframe _ _
    (.forward ⟨_,rfl⟩ (.backward ⟨_,rfl⟩ (.box ..) (.box ..)) (.box ..))
  have p := hl.preserved id F (show l.Label id from (m,cap))
  have q := hr.preserved id F (show r.Label id from ((d,cap),cap))
  simp only [l,r,c,a,value,transport,Frame.plug,Frame.place,Move.iso,
    Boundary.conjugate,obj,join,Boundary.split,Function.comp_apply,id_eq,Iso.refl_hom,
    tensorHom_id,id_whiskerRight,
    Category.id_comp,Category.comp_id,Category.assoc] at p q
  unfold WeakCounit at h ⊢
  rw [h] at p
  exact p.trans q.symm

theorem WeakUnit.map {cup : 𝟙_ C ⟶ A ⊗ A} (h : WeakUnit d cup m) :
    WeakUnit (F.map d ≫ δ F A A) (ε F ≫ F.map cup ≫ δ F A A) (μ F A A ≫ F.map m) := by
  let a := wire A
  let c := box .empty (a ⋆ᵇ a)
  let l := after (.right .hole a) c (box a (a ⋆ᵇ a))
  let r := reframe (Move.left .empty).symm (.refl _)
    (backward c (forward c (box (a ⋆ᵇ a) a)))
  have hl : l.Tree := Glued.after ⟨_,rfl⟩ (.box ..) (.box ..)
  have hr : r.Tree := Glued.reframe _ _
    (.backward ⟨_,rfl⟩ (.box ..) (.forward ⟨_,rfl⟩ (.box ..) (.box ..)))
  have p := hl.preserved id F (show l.Label id from (cup,d))
  have q := hr.preserved id F (show r.Label id from (cup,(cup,m)))
  simp only [l,r,c,a,value,transport,Frame.plug,Frame.place,Move.iso,
    Boundary.conjugate,obj,join,Boundary.split,Function.comp_apply,id_eq,Iso.refl_hom,
    Iso.symm_hom,tensorHom_id,id_whiskerRight,
    Category.id_comp,Category.comp_id,Category.assoc] at p q
  unfold WeakUnit at h ⊢
  simp only [Category.assoc] at h ⊢
  rw [h] at p
  exact p.trans q.symm

end CatLib.WeakBimonoid
