/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:25:41 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CutComparison
public import CatLib.FusionCategory.Frobenius.RepeatedProjection

/-! # Word estimates in arbitrary outer contexts

Keep the order of outer restrictions and quotients. A map of words
acts with the same bound in every such context, by naturality and
attainment of the quotient norms. No commutation of a restriction
with an earlier quotient is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.WordCoordinates
open CategoryTheory MonoidalCategory Limits Module
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    {Word : C → Prop} {s : WordMoves Word} {p : PivotalStructure C}
    {w : AbsoluteValue k ℝ≥0} (t : WordCoordinates s p w)

/-- Only middle words require norms. Outer factors may already have
been restricted or divided out, in either order. -/
structure Context (F : C ⥤ C) where
  size : ∀ (X : C) (j : SimpleClass C), (j.rep ⟶ F.obj X) → ℝ≥0
  laws : ∀ {X}, Word X → ∀ j, UltrametricNormLaws w (size X j)
  bound : ∀ {X Y}, Word X → Word Y → ∀ (f : X ⟶ Y) j x,
    size Y j (x ≫ F.map f) ≤ size X j x * t.norm.size f

def initialContext {D : SimpleClass C → C} (u : ∀ j, D j ⟶ j.rep) [∀ j, Epi (u j)]
    (hd : ∀ j, Word (D j)) : t.Context (𝟭 C) where
  size := t.columnSize u
  laws h j := t.column_laws u h j (hd j)
  bound := by
    intro X Y hx hy f j x
    change t.norm.size (u j ≫ x ≫ f) ≤ _
    rw [← Category.assoc]
    exact t.norm.comp_le (hd j) hx hy _ _

namespace Context
variable {t} {F G : C ⥤ C} (c : t.Context F)

def restrict (i : G ⟶ F) (hi : ∀ X, Mono (i.app X)) : t.Context G where
  size X j x := c.size X j (x ≫ i.app X)
  laws := by
    intro X hx j
    constructor
    · intro x h
      let := hi X
      exact (c.laws hx j).pos _ fun he => h ((cancel_mono (i.app X)).mp (by simpa using he))
    · intro a x
      rw [Linear.smul_comp, (c.laws hx j).scalar]
    · intro x y
      rw [Preadditive.add_comp]
      exact (c.laws hx j).add _ _
  bound := by
    intro X Y hx hy f j x
    rw [Category.assoc, i.naturality, ← Category.assoc]
    exact c.bound hx hy f j _

/-- Quotient in the specified order. Both the upper estimate for every
representative and a minimizing lift are retained. -/
theorem quotient (hc : HasSphericalCompleteness w) (hr : Function.Surjective w)
    (q : F ⟶ G) (hq : ∀ X, IsSplitEpi (q.app X)) :
    ∃ d : t.Context G, ∀ X, Word X → ∀ j,
      (∀ x, d.size X j (x ≫ q.app X) ≤ c.size X j x) ∧
      ∀ y, ∃ x, x ≫ q.app X = y ∧ c.size X j x = d.size X j y := by
  have ex (X : C) (j : SimpleClass C) :
      ∃ m : (j.rep ⟶ G.obj X) → ℝ≥0, Word X → UltrametricNormLaws w m ∧
        (∀ x, m (x ≫ q.app X) ≤ c.size X j x) ∧
        ∀ y, ∃ x, x ≫ q.app X = y ∧ c.size X j x = m y := by
    by_cases hx : Word X
    · let := hq X
      have onto : Function.Surjective (Linear.rightComp k j.rep (q.app X)) := by
        intro y
        exact ⟨y ≫ section_ (q.app X), by simp⟩
      obtain ⟨m, hm, _, he, hl⟩ := (c.laws hx j).quotient_norm hc (fun _ => hr _) _ onto
      exact ⟨m, fun _ => ⟨hm, he, hl⟩⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose m hm using ex
  refine ⟨⟨m, fun {_} h j => (hm _ j h).1, ?_⟩, fun X hx j => (hm X j hx).2⟩
  intro X Y hx hy f j y
  obtain ⟨x, rfl, he⟩ := (hm X j hx).2.2 y
  rw [← he, Category.assoc, ← q.naturality, ← Category.assoc]
  exact ((hm Y j hy).2.1 _).trans (c.bound hx hy f j x)

/-- Substituting a word expression with contractive action on word maps. -/
def precompose (H : C ⥤ C) (h : ∀ {X}, Word X → Word (H.obj X))
    (hb : ∀ {X Y}, Word X → Word Y → ∀ f : X ⟶ Y, t.norm.size (H.map f) ≤ t.norm.size f) :
    t.Context (H ⋙ F) where
  size X := c.size (H.obj X)
  laws hx j := c.laws (h hx) j
  bound hx hy f j x := (c.bound (h hx) (h hy) _ j x).trans (mul_le_mul_right (hb hx hy f) _)

end Context
end CatLib.Frobenius.WordCoordinates
