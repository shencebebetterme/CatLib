/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:35:19 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Fibre.Hopf
public import Mathlib.CategoryTheory.Limits.Shapes.End

/-! # The coend representing transformations into left tensoring -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Fibre
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C D : Type*} [Category* C] [Category* D]
open MonoidalCategory Opposite
variable [MonoidalCategory D] [LeftRigidCategory D] {A : D ⥤ D} {N L : D}

def integrand (A : D ⥤ D) : Dᵒᵖ ⥤ D ⥤ D where
  obj i := A ⋙ tensorRight (ᘁi.unop)
  map f :=
    { app j := A.obj j ◁ (ᘁf.unop)
      naturality _ _ g := (whisker_exchange _ _).symm }
  map_id i := by ext; simp
  map_comp f g := by ext; simp [comp_leftAdjointMate,whiskerLeft_comp]

theorem slide {X Y Z : D} (f : X ⟶ Y) (p : Z ⟶ N ⊗ X) :
    Z ◁ (ᘁf) ≫ (tensorRightHomEquiv Z (ᘁX) X N).symm p =
      (tensorRightHomEquiv Z (ᘁY) Y N).symm (p ≫ N ◁ f) := by
  dsimp only [tensorRightHomEquiv,Equiv.coe_fn_symm_mk]
  rw [comp_whiskerRight,whisker_exchange_assoc,assoc,associator_naturality_right_assoc,
    associator_naturality_middle_assoc,← whiskerLeft_comp_assoc,
    ← whiskerLeft_comp_assoc,leftAdjointMate_comp_evaluation]

variable (p : A ⟶ tensorLeft N)

def coeff (i : D) : A.obj i ⊗ (ᘁi) ⟶ N :=
  (tensorRightHomEquiv _ (ᘁi) i _).symm (p.app i)

theorem dinatural {i j : D} (f : i ⟶ j) :
    ((integrand A).map f.op).app i ≫ coeff p i =
      ((integrand A).obj (op j)).map f ≫ coeff p j := by
  change A.obj i ◁ (ᘁf) ≫ coeff p i = A.map f ▷ (ᘁj) ≫ coeff p j
  erw [coeff,coeff,slide,← p.naturality,tensorRightHomEquiv_symm_naturality]

def ofCowedge (c : Cowedge (integrand A)) : A ⟶ tensorLeft c.pt where
  app i := tensorRightHomEquiv (A.obj i) (ᘁi) i _ (c.π i)
  naturality i j f := by
    apply (tensorRightHomEquiv (A.obj i) (ᘁj) j _).symm.injective
    change (tensorRightHomEquiv _ _ _ _).symm (A.map f ≫ _) =
      (tensorRightHomEquiv _ _ _ _).symm (_ ≫ c.pt ◁ f)
    rw [tensorRightHomEquiv_symm_naturality,← slide,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact (Cowedge.condition c f).symm

def post (g : N ⟶ L) : A ⟶ tensorLeft L := p ≫ (tensoringLeft D).map g

theorem post_coeff (g : N ⟶ L) (i : D) :
    coeff (post p g) i = coeff p i ≫ g := by
  apply (tensorRightHomEquiv _ (ᘁi) i _).injective
  rw [coeff,coeff,tensorRightHomEquiv_naturality,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rfl

def wedge : Cowedge (integrand A) :=
  Cowedge.mk N (coeff p) (fun _ _ f => dinatural p f)

def isColimit (h : ∀ L, Function.Bijective (post p (L := L))) : IsColimit (wedge p) := by
  let d (c : Cowedge (integrand A)) := ((h c.pt).2 (ofCowedge c)).choose
  have hd (c : Cowedge (integrand A)) : post p (d c) = ofCowedge c :=
    ((h c.pt).2 (ofCowedge c)).choose_spec
  refine Multicofork.IsColimit.mk _ d ?_ ?_
  · intro c i
    change coeff p i ≫ d c = c.π i
    rw [← post_coeff,hd]
    exact Equiv.symm_apply_apply _ _
  · intro c g hg
    apply (h c.pt).1
    rw [hd]
    ext i
    apply (tensorRightHomEquiv (A.obj i) (ᘁi) i _).symm.injective
    change coeff (post p g) i = coeff (ofCowedge c) i
    rw [post_coeff]
    exact (hg i).trans (Equiv.symm_apply_apply _ _).symm

theorem universal (c : Cowedge (integrand A)) (t : IsColimit c) (L : D) :
    Function.Bijective (post (ofCowedge c) (L := L)) := by
  have d (i : D) : coeff (ofCowedge c) i = c.π i := Equiv.symm_apply_apply _ _
  constructor
  · intro f g e
    apply Cowedge.IsColimit.hom_ext t
    intro i
    rw [← d,← post_coeff,← post_coeff,e]
  · intro p
    refine ⟨Cowedge.IsColimit.desc t (coeff p) (fun _ _ f => dinatural p f),?_⟩
    ext i
    apply (tensorRightHomEquiv (A.obj i) (ᘁi) i _).symm.injective
    exact ((post_coeff _ _ _).trans (by rw [d,Cowedge.IsColimit.π_desc]; rfl))

end CatLib.Bimonad.Fibre
