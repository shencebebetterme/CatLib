/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 00:53:23 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Prebimonoidal

/-! # Natural families of lax Yang–Baxter operators -/

@[expose] public section
namespace CatLib.Prebimonoidal
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]

variable {I : Type*} [Category* I]

def Braid {A B X : C} (f : A ⊗ B ⟶ B ⊗ A) (g : A ⊗ X ⟶ X ⊗ A)
    (h : B ⊗ X ⟶ X ⊗ B) : Prop :=
  f ▷ X ≫ (α_ B A X).hom ≫ B ◁ g ≫ (α_ B X A).inv ≫ h ▷ A =
    (α_ A B X).hom ≫ A ◁ h ≫ (α_ A X B).inv ≫ g ▷ B ≫
      (α_ X A B).hom ≫ X ◁ f ≫ (α_ X B A).inv

structure Family (T : I ⥤ C) where
  op (i j : I) : T.obj i ⊗ T.obj j ⟶ T.obj j ⊗ T.obj i
  natural {i j a b : I} (u : i ⟶ a) (v : j ⟶ b) :
    (T.map u ⊗ₘ T.map v) ≫ op a b = op i j ≫ (T.map v ⊗ₘ T.map u)
  braid (i j l : I) : Braid (op i j) (op i l) (op j l)

variable (F : C ⥤ D) [F.LaxMonoidal] [F.OplaxMonoidal]
open StringDiagram StringDiagram.Boundary StringDiagram.Diagram

theorem Braid.map [IsSeparableFrobenius F] {A B X : C}
    {f : A ⊗ B ⟶ B ⊗ A} {g : A ⊗ X ⟶ X ⊗ A} {h : B ⊗ X ⟶ X ⊗ B}
    (e : Braid f g h) : Braid (conjugate F f) (conjugate F g) (conjugate F h) := by
  let t (U V : C) := box (wire U ⋆ᵇ wire V) (wire V ⋆ᵇ wire U)
  let s := after (.right .hole (wire A))
    (reframe (.refl _) (Move.assoc _ _ _).symm (forward (t A B) (t A X))) (t B X)
  let r := reframe (.assoc _ _ _) (Move.assoc _ _ _).symm
    (after (.left (wire X) .hole)
      (reframe (.refl _) (.assoc _ _ _) (backward (t B X) (t A X))) (t A B))
  have hs : s.Connected := Glued.after (.pair (.wire _) (.wire _))
    (.reframe _ _ (.forward (.wire _) (.box ..) (.box ..))) (.box ..)
  have hr : r.Connected := Glued.reframe _ _ (.after (.pair (.wire _) (.wire _))
    (.reframe _ _ (.backward (.wire _) (.box ..) (.box ..))) (.box ..))
  have l := hs.preserved id F (show s.Label id from ((f,g),h))
  have u := hr.preserved id F (show r.Label id from ((h,g),f))
  simp only [s,r,t,value,transport,Move.iso,Frame.plug,Frame.place,Boundary.conjugate,
    obj,join,Boundary.split,Function.comp_apply,id_eq,Iso.refl_hom,Iso.symm_hom,
    tensorHom_id,id_whiskerRight,Category.id_comp,Category.comp_id,
    Category.assoc] at l u
  unfold Braid at e
  rw [e] at l
  exact l.trans u.symm

variable {T : I ⥤ C}

/-- The conjugates form a natural family even when the input switches
have different colors. -/
def Family.image [IsSeparableFrobenius F] (y : Family T) : Family (T ⋙ F) where
  op i j := conjugate F (y.op i j)
  natural u v := by
    simp only [Functor.comp_map,conjugate,μ_natural_assoc,Category.assoc,δ_natural]
    rw [← F.map_comp_assoc,y.natural,Functor.map_comp,Category.assoc]
  braid i j l := (y.braid i j l).map F

def Relative (y : Family T) (z : Family (T ⋙ F)) : Prop :=
  ∀ i j l m : I, Compatible (T.obj i) (T.obj m) F (y.op j l) (z.op j l)

theorem relative_image [IsSeparableFrobenius F] (y : Family T) :
    Relative F y (y.image F) :=
  fun _ _ _ _ => compatible_conjugate ..

variable {F}

theorem Relative.comp {G : D ⥤ E} [G.LaxMonoidal] [G.OplaxMonoidal]
    {y : Family T} {z : Family (T ⋙ F)} {a : Family ((T ⋙ F) ⋙ G)}
    (h : Relative F y z) (j : Relative G z a) : Relative (F ⋙ G) y a :=
  fun i b l m => (h i b l m).comp (j i b l m)

end CatLib.Prebimonoidal
