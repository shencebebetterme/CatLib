/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 23:05:51 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.Recognition

/-! # Recognition on arbitrary even tensor powers -/

@[expose] public section
noncomputable section
namespace CatLib.BraidTower
open CategoryTheory Category MonoidalCategory Limits FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
variable {C : Type*} [Category.{0} C] [BraidedFusionCategory ℂ C]
local notation "L" => SimpleClass C
variable {X Y Z : C}
open MonoidalLinear MonoidalPreadditive ArtinBraid BraidedCategory
variable {p : Parameters}

variable {D : Type*} [Category.{0} D] [BraidedFusionCategory ℂ D]
    {X' Y' Z' : D} [Simple X] [Simple X'] {s : Skein p X} {t : Skein p X'}
open Skein
open TensorLink
variable {n : ℕ}
variable {A B H I : C} {A' B' H' I' : D}
variable {Z' : D}
open BraidedCategory
namespace Strands

def Anchored (a : Strands s t A A') (u : Retract (𝟙_ C) A) (v : Retract (𝟙_ D) A') : Prop :=
  ∀ {Z Z'} (P : Place X X' Z Z'), Matched s t (a.act P) (a.act P)
    (Z ◁ (u.r ≫ u.i)) (Z' ◁ (v.r ≫ v.i))

theorem Anchored.projection {a : Strands s t A A'} {u : Retract (𝟙_ C) A}
    {v : Retract (𝟙_ D) A'} (h : a.Anchored u v) :
    Matched s t a.point a.point (u.r ≫ u.i) (v.r ≫ v.i) := by
  have q := a.into.comp ((h (empty X X')).comp a.out)
  simpa only [leftUnitor_naturality,Iso.inv_hom_id_assoc] using q

private theorem double_on (Z : C) (u : Retract (𝟙_ C) A) :
    (α_ Z A A).inv ≫ (Z ◁ (u.r ≫ u.i)) ▷ A ≫
      (Z ⊗ A) ◁ (u.r ≫ u.i) ≫ (α_ Z A A).hom =
    Z ◁ ((unitPair u).r ≫ (unitPair u).i) := by
  rw [unitPair_proj,MonoidalCategory.tensorHom_def,whiskerLeft_comp]
  monoidal

theorem Anchored.double {a : Strands s t A A'} {u : Retract (𝟙_ C) A}
    {v : Retract (𝟙_ D) A'} (h : a.Anchored u v) :
    (a.join a).Anchored (unitPair u) (unitPair v) := by
  intro Z Z' P
  rw [← double_on,← double_on]
  exact (a.assoc_inv a P).comp ((a.right (h P)).comp ((h (a.act P)).comp (a.assoc_hom a P)))

theorem large (s : Skein p X) (t : Skein p X') (m : ℕ) :
    ∃ (A : C) (A' : D) (a : Strands s t A A') (u : Retract (𝟙_ C) A) (v : Retract (𝟙_ D) A')
      (d : ℕ), m < d ∧ (∀ {Z Z'} (P : Place X X' Z Z'), (a.act P).length = P.length + 2*d) ∧
      a.Cross a ∧ a.Anchored u v := by
  induction m with
  | zero =>
    exact ⟨_,_,pair s t,s.unit,t.unit,1,by decide,fun _ => rfl,
      Cross.double (single_cross s t),unit_on_pair s t⟩
  | succ m ih =>
    obtain ⟨A,A',a,u,v,d,b,h,c,e⟩ := ih
    refine ⟨_,_,a.join a,unitPair u,unitPair v,d+d,by omega,?_,c.double,e.double⟩
    intro Z Z' P
    change (a.act (a.act P)).length = _
    rw [h,h]
    omega

end Strands

open Strands

/-- An even tensor power large enough to contain all simples may be
chosen separately for the two generators. -/
theorem recognition_even (l : s.Spans) (r : t.Spans)
    (a : ∃ m, ∀ d : ℕ, m < d → Covers (tower X (2*d)))
    (b : ∃ m, ∀ d : ℕ, m < d → Covers (tower X' (2*d))) :
    ∃ F : C ≌ D, F.functor.Linear ℂ ∧ Nonempty F.functor.Braided := by
  obtain ⟨i,a⟩ := a
  obtain ⟨j,b⟩ := b
  obtain ⟨A,A',w,u,v,d,bound,len,c,e⟩ := large s t (i+j)
  obtain ⟨S⟩ := blocks l r w c e.projection
  have h : w.point.length = 2*d := (len (empty X X')).trans (Nat.zero_add _)
  have ca : Covers (tower X w.point.length) := by rw [h]; exact a d (by omega)
  have cb : Covers (tower X' w.point.length) := by rw [h]; exact b d (by omega)
  exact S.braided (fun k => ⟨(ca k).some.trans w.point.left.retract⟩)
    (fun k => ⟨(cb k).some.trans w.point.right.retract⟩)

end CatLib.BraidTower
