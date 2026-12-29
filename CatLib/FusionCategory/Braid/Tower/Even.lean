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
variable {p : Parameters} {σ : Shape}

variable {D : Type*} [Category.{0} D] [BraidedFusionCategory ℂ D]
    {X' Y' Z' : D} [Simple X] [Simple X'] {s : Skein p X σ} {t : Skein p X' σ}
open Skein
open TensorLink
variable {n : ℕ}
variable {A B H I : C} {A' B' H' I' : D}
variable {Z' : D}
open BraidedCategory
namespace Strands

theorem large (s : Skein p X) (t : Skein p X') (m : ℕ) :
    ∃ (A : C) (A' : D) (a : Strands s.system t.system A A') (u : Retract (𝟙_ C) A) (v : Retract (𝟙_ D) A')
      (d : ℕ), m < d ∧ (∀ {Z Z'} (P : Place X X' Z Z'), (a.act P).length = P.length + 2*d) ∧
      a.Cross a ∧ a.Anchored u v := by
  induction m with
  | zero =>
    exact ⟨_,_,pair s.system t.system,s.unit,t.unit,1,by decide,fun _ => rfl,
      Cross.double (single_cross s t),unit_on_pair s.system t.system⟩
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
theorem recognition_even {s : Skein p X} {t : Skein p X'} (l : s.Spans) (r : t.Spans)
    (a : ∃ m, ∀ d : ℕ, m < d → Covers (tower X (2*d)))
    (b : ∃ m, ∀ d : ℕ, m < d → Covers (tower X' (2*d))) :
    ∃ F : C ≌ D, F.functor.Linear ℂ ∧ Nonempty F.functor.Braided := by
  obtain ⟨i,a⟩ := a
  obtain ⟨j,b⟩ := b
  obtain ⟨A,A',w,u,v,d,bound,len,c,e⟩ := large s t (i+j)
  have h : w.point.length = 2*d := (len (empty X X')).trans (Nat.zero_add _)
  refine recognize l r w c e.projection ?_ ?_ <;> rw [h]
  · exact a d (by omega)
  exact b d (by omega)

end CatLib.BraidTower
