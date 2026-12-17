/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:43:38 +08:00
-/
module

public import CatLib.TwoCategory.Local.Gray.Map
public import CatLib.TwoCategory.Local.Gray.Holonomy
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-! # Local maps and local 2-cells

Décoppet–Xu, *Local Modules in Braided Monoidal 2-Categories*,
Definitions 2.1.2 and 2.1.3 (https://arxiv.org/abs/2307.02843).
The two paths in equation (24) are natural isomorphisms on the
whole hom category of right module maps. Local maps are exactly the
full subcategory on which the components agree.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}

namespace Algebra.RightModule
open scoped CategoryTheory.Prod
variable {A X Y : B} {S : Algebra G A} {b : Braiding G} {k : S.Braided b}
    {M : S.RightModule X} {N : S.RightModule Y}

namespace Holonomy

/-- Paste two commuting squares, natural in a category of 1-cells. -/
def paste {C : Type*} [Category* C] {P Q R P' Q' R' : B}
    {F : C ⥤ (P ⟶ P')} {H : C ⥤ (Q ⟶ Q')} {K : C ⥤ (R ⟶ R')}
    {p : P ⟶ Q} {p' : P' ⟶ Q'} {q : Q ⟶ R} {q' : Q' ⟶ R'}
    (u : F ⋙ postcomp P p' ≅ H ⋙ precomp Q' p)
    (v : H ⋙ postcomp Q q' ≅ K ⋙ precomp R' q) :
    F ⋙ postcomp P (p' ≫ q') ≅ K ⋙ precomp R' (p ≫ q) :=
  Functor.isoWhiskerLeft F (associatorNatIsoLeft P p' q').symm ≪≫
    Functor.isoWhiskerRight u (postcomp P q') ≪≫
    Functor.isoWhiskerLeft H (associatorNatIsoMiddle p q') ≪≫
    Functor.isoWhiskerRight v (precomp R' p) ≪≫
    Functor.isoWhiskerLeft K (associatorNatIsoRight p q R').symm

variable (M N)

/-- Tensor each module map on the right with the algebra object. -/
abbrev right := M.forget N ⋙ (G.tensoringRight A).mapFunctor X Y

/-- Tensor each module map on the left with the algebra object. -/
abbrev left := M.forget N ⋙ (G.tensoringLeft A).mapFunctor X Y

/-- Pseudonaturality of the first crossing, restricted to module maps. -/
def slide₁ (b : Braiding G) :
    right M N ⋙ postcomp _ (b.braid.atPair Y A) ≅
      left M N ⋙ precomp _ (b.braid.atPair X A) :=
  NatIso.ofComponents (fun F => b.braid.slide F.hom (𝟙 A)) fun {F H} u =>
    b.braid.naturality_naturality (a := (X,A)) (b := (Y,A)) (f := (F.hom,𝟙 A))
      (g := (H.hom,𝟙 A)) (u.cell ×ₘ 𝟙 (𝟙 A))

/-- Pseudonaturality of the second crossing, restricted to module maps. -/
def slide₂ (b : Braiding G) :
    left M N ⋙ postcomp _ (b.braid.atPair A Y) ≅
      right M N ⋙ precomp _ (b.braid.atPair A X) :=
  NatIso.ofComponents (fun F => b.braid.slide (𝟙 A) F.hom) fun {F H} u =>
    b.braid.naturality_naturality (a := (A,X)) (b := (A,Y)) (f := (𝟙 A,F.hom))
      (g := (𝟙 A,H.hom)) (𝟙 (𝟙 A) ×ₘ u.cell)

/-- Naturality of the module comparisons is precisely the module 2-cell law. -/
def actIso : M.forget N ⋙ precomp Y M.act ≅ right M N ⋙ postcomp _ N.act :=
  NatIso.ofComponents (fun F => F.act) (fun u => u.comm)

/-- Common input of equation (24). -/
abbrev source (b : Braiding G) : M.Map N ⥤ (G.obj X A ⟶ Y) :=
  right M N ⋙ postcomp _ (b.braid.atPair Y A ≫ b.braid.atPair A Y ≫ N.act)

/-- Common output of equation (24). -/
abbrev target : M.Map N ⥤ (G.obj X A ⟶ Y) := M.forget N ⋙ precomp Y M.act

variable {M N} (h : M.Holonomy k) (t : N.Holonomy k)

/-- Slide through both crossings and the action, then use the source holonomy. -/
def viaSource : source M N b ≅ target M N :=
  paste (slide₁ M N b) (paste (slide₂ M N b) (actIso M N).symm) ≪≫
    Functor.isoWhiskerLeft (M.forget N) ((precomposing _ _ Y).mapIso h.hol)

/-- Use the target holonomy, then the action comparison. -/
def viaTarget : source M N b ≅ target M N :=
  Functor.isoWhiskerLeft (right M N) ((postcomposing (G.obj X A) _ _).mapIso t.hol) ≪≫
    (actIso M N).symm

/-- The local module map condition, equation (24). -/
def Compatible : ObjectProperty (M.Map N) := fun F =>
  (viaSource (N := N) h).hom.app F = (viaTarget (M := M) t).hom.app F

/-- Local maps and all right module 2-cells between them. -/
abbrev Map := (h.Compatible t).FullSubcategory

/-- Forget the locality equation. -/
abbrev forget : h.Map t ⥤ M.Map N := (h.Compatible t).ι

/-- Forgetting the locality of maps is fully faithful. -/
def fullyFaithful : (h.forget t).FullyFaithful := (h.Compatible t).fullyFaithfulι

end Holonomy
end Algebra.RightModule
end CatLib.TwoCategory.Gray
