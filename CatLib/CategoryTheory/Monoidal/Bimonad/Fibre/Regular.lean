/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:36:20 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Fibre.Coend

/-! # Existence of the left adjoint to the left regular representation -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Fibre
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C D : Type*} [Category* C] [Category* D]
open MonoidalCategory
variable [MonoidalCategory D] {U : D ⥤ C} {I : C ⥤ D ⥤ D}
    (q : U ⋙ I ≅ tensoringLeft D)
variable [I.Full] [I.Faithful]

def realize (X : C) (Y : D) : (X ⟶ U.obj Y) ≃ (I.obj X ⟶ tensorLeft Y) :=
  (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful I).homEquiv.trans
    (q.app Y).homToEquiv

theorem realize_natural (X : C) {Y Z : D} (g : Y ⟶ Z) (f : X ⟶ U.obj Y) :
    realize q X Z (f ≫ U.map g) = post (realize q X Y f) g := by
  change I.map (f ≫ U.map g) ≫ q.hom.app Z =
    (I.map f ≫ q.hom.app Y) ≫ (tensoringLeft D).map g
  erw [I.map_comp,assoc,q.hom.naturality,assoc]

variable [LeftRigidCategory D]

def wedgeOfAdj {F : C ⥤ D} (a : F ⊣ U) (X : C) : Cowedge (integrand (I.obj X)) :=
  wedge (realize q X _ (a.unit.app X))

def colimitOfAdj {F : C ⥤ D} (a : F ⊣ U) (X : C) : IsColimit (wedgeOfAdj q a X) := by
  apply isColimit
  intro L
  have h : (post (realize q X _ (a.unit.app X)) (L := L)) =
      ((a.homEquiv X L).trans (realize q X L)) := by
    funext g
    exact (realize_natural q X g (a.unit.app X)).symm
  rw [h]
  exact Equiv.bijective _

section
variable [∀ X, HasCoend (integrand (I.obj X))]

def family (X : C) : I.obj X ⟶ tensorLeft (coend (integrand (I.obj X))) :=
  ofCowedge (A := I.obj X) (colimit.cocone _)

def presentation (X : C) (Y : D) :
    (coend (integrand (I.obj X)) ⟶ Y) ≃ (X ⟶ U.obj Y) :=
  (Equiv.ofBijective (post (family (I := I) X))
    (universal (A := I.obj X) _ (colimit.isColimit _) Y)).trans (realize q X Y).symm

theorem presentation_natural (X : C) (Y Z : D) (g : Y ⟶ Z)
    (h : coend (integrand (I.obj X)) ⟶ Y) :
    presentation q X Z (h ≫ g) = presentation q X Y h ≫ U.map g := by
  apply (realize q X Z).injective
  rw [realize_natural]
  unfold presentation
  rw [Equiv.trans_apply,Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  change post (family (I := I) X) (h ≫ g) = post (post (family (I := I) X) h) g
  rw [post,post,post,CategoryTheory.Functor.map_comp,assoc]

def leftAdjoint : C ⥤ D :=
  CategoryTheory.Adjunction.leftAdjointOfEquiv (presentation q) (presentation_natural q)

def adj : leftAdjoint q ⊣ U :=
  CategoryTheory.Adjunction.adjunctionOfEquivLeft (presentation q) (presentation_natural q)

theorem leftAdjoint_obj (X : C) :
    (leftAdjoint q).obj X = coend (integrand (I.obj X)) := rfl

theorem right_hopf [MonoidalCategory C] [U.Monoidal] :
    letI := (adj q).leftAdjointOplaxMonoidal
    RightFusionInvertible (adj q).toMonad := by
  let := (adj q).leftAdjointOplaxMonoidal
  exact right (adj q)
end

include q in
/-- Theorem 7.7(b). The paper's right dual is mathlib's left dual. -/
theorem coend_iff :
    U.IsRightAdjoint ↔ ∀ X, HasCoend (integrand (I.obj X)) := by
  constructor
  · rintro ⟨F,⟨a⟩⟩ X
    exact ⟨⟨_,colimitOfAdj q a X⟩⟩
  · intro h
    exact ⟨_,⟨adj q⟩⟩

end CatLib.Bimonad.Fibre
