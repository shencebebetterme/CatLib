/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:27:26 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Restriction
public import Mathlib.CategoryTheory.Adjunction.PartialAdjoint


/-! # Universal maps relative to an embedding

A pairing identifies maps out of F(A) with maps out of J(A) to a
nerve N(Z). If each pairing is bijective, F preserves every colimit
preserved by J, and is linear whenever J and N are linear.
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Sketch
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w t s
variable {P : Type v} {E : Type w} {M : Type t}
  [Category.{u} P] [Category.{u} E] [Category.{u} M]
  {J : P ⥤ M} {N : E ⥤ M} {F : P ⥤ E}

/-- A family of maps on Hom sets natural in both variables. -/
structure Pairing (J : P ⥤ M) (N : E ⥤ M) (F : P ⥤ E) where
  app : ∀ (A : P) (Z : E), (F.obj A ⟶ Z) → (J.obj A ⟶ N.obj Z)
  left : ∀ {A B : P} {Z : E} (f : A ⟶ B) (g : F.obj B ⟶ Z),
    app A Z (F.map f ≫ g) = J.map f ≫ app B Z g
  right : ∀ {A : P} {Z W : E} (g : F.obj A ⟶ Z) (f : Z ⟶ W),
    app A W (g ≫ f) = app A Z g ≫ N.map f

namespace Pairing
variable (p : Pairing J N F)

def Universal : Prop := ∀ A Z, Function.Bijective (p.app A Z)

variable {p} (h : p.Universal)

def Universal.equiv (A : P) (Z : E) :
    (F.obj A ⟶ Z) ≃ (J.obj A ⟶ N.obj Z) := Equiv.ofBijective _ (h A Z)

theorem Universal.left {A B : P} {Z : E} (f : A ⟶ B) (g : J.obj B ⟶ N.obj Z) :
    F.map f ≫ (h.equiv B Z).symm g = (h.equiv A Z).symm (J.map f ≫ g) := by
  apply (h.equiv A Z).injective
  rw [Equiv.apply_symm_apply]
  change p.app _ _ _ = _
  rw [p.left]
  exact congrArg (J.map f ≫ ·) ((h.equiv B Z).apply_symm_apply g)

theorem Universal.right {A : P} {Z W : E} (g : J.obj A ⟶ N.obj Z) (f : Z ⟶ W) :
    (h.equiv A Z).symm g ≫ f = (h.equiv A W).symm (g ≫ N.map f) := by
  apply (h.equiv A W).injective
  rw [Equiv.apply_symm_apply]
  change p.app _ _ _ = _
  rw [p.right]
  exact congrArg (· ≫ N.map f) ((h.equiv A Z).apply_symm_apply g)

variable {K : Type s} [Category* K] {D : K ⥤ P}

/-- Transpose a cocone on F to one on J. -/
def cocone (p : Pairing J N F) (c : Cocone (D ⋙ F)) : Cocone (D ⋙ J) where
  pt := N.obj c.pt
  ι :=
    { app i := p.app (D.obj i) c.pt (c.ι.app i)
      naturality i j f := by
        change J.map (D.map f) ≫ _ = _ ≫ 𝟙 _
        rw [comp_id,← p.left]
        exact congrArg (p.app _ _) (c.w f) }

def Universal.isColimit {c : Cocone D} (hc : IsColimit (J.mapCocone c)) :
    IsColimit (F.mapCocone c) where
  desc d := (h.equiv c.pt d.pt).symm (hc.desc (p.cocone d))
  fac d i := by
    change F.map (c.ι.app i) ≫ _ = _
    have e : J.map (c.ι.app i) ≫ hc.desc (p.cocone d) =
        h.equiv _ _ (d.ι.app i) := hc.fac (p.cocone d) i
    exact (h.left (c.ι.app i) (hc.desc (p.cocone d))).trans
      ((congrArg (h.equiv _ _).symm e).trans (Equiv.symm_apply_apply _ _))
  uniq d m hm := by
    apply (h.equiv c.pt d.pt).injective
    rw [Equiv.apply_symm_apply]
    apply hc.hom_ext
    intro i
    rw [hc.fac]
    change J.map (c.ι.app i) ≫ p.app _ _ m = _
    rw [← p.left]
    exact congrArg (p.app _ _) (hm i)

include h in
theorem Universal.preserves [PreservesFiniteColimits J] : PreservesFiniteColimits F := by
  refine ⟨fun K _ _ => ⟨fun {D} => ⟨fun {c} hc => ⟨?_⟩⟩⟩⟩
  exact h.isColimit (isColimitOfPreserves J hc)

include h in
theorem Universal.linear (k : Type*) [CommRing k] [Preadditive P] [Preadditive E]
    [Preadditive M] [Linear k P] [Linear k E] [Linear k M] [J.Linear k] [N.Linear k] :
    F.Linear k := by
  apply (Functor.linear_iff k F).mpr
  intro A a
  apply (h A _).1
  rw [← comp_id (F.map _),p.left,J.map_smul,J.map_id,Linear.smul_comp,id_comp]
  conv_rhs => rw [← id_comp (a • 𝟙 (F.obj A)),p.right,N.map_smul,N.map_id,Linear.comp_smul,comp_id]

end Pairing

end CatLib.Kelly.Sketch
