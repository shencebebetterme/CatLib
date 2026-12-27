/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 13:37:57 +08:00
-/
module
/-
The biadjoint pairs of a planar pivotal structure.
-/
public import CatLib.CategoryTheory.Bicategory.Pivotal
public import CatLib.CategoryTheory.Bicategory.Biadjunction.Loop

@[expose] public section
/-!
# The biadjoint pairs of a planar pivotal structure

A planar pivotal structure makes every 1-morphism `f` biadjoint to its dual.  These pairs and
their composites are compatible with the structure, and the rotation by a full turn between two
such pairs is the identity: this is the axiom that the two mates of a 2-morphism agree.

## Main results

* `CategoryTheory.Bicategory.PlanarPivotal.biadjunction`: the biadjoint pair of a 1-morphism.
* `CategoryTheory.Bicategory.Biadjunction.IsPivotal.rotate_eq`: rotations are trivial.
-/

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}

/-- An adjunction along an equality of right adjoints. -/
def Adjunction.ofEqRight {f : a ⟶ b} {g g' : b ⟶ a} (h : g = g') (adj : f ⊣ g) : f ⊣ g' :=
  h ▸ adj

/-- Mates for adjunctions along equalities of right adjoints. -/
theorem conjugateEquiv_ofEqRight {l₁ l₂ : a ⟶ b} {r₁ r₁' r₂ r₂' : b ⟶ a} (h₁ : r₁ = r₁')
    (h₂ : r₂ = r₂') (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (x : l₂ ⟶ l₁) :
    conjugateEquiv (adj₁.ofEqRight h₁) (adj₂.ofEqRight h₂) x =
      eqToHom h₁.symm ≫ conjugateEquiv adj₁ adj₂ x ≫ eqToHom h₂ := by
  subst h₁ h₂
  simp [Adjunction.ofEqRight]

namespace PlanarPivotal

/-- The counit of an adjunction along an equality of right adjoints. -/
theorem counit_ofEqRight {a b : B} {f : a ⟶ b} {g g' : b ⟶ a} (e : g = g') (adj : f ⊣ g) :
    (adj.ofEqRight e).counit = eqToHom (congrArg (· ≫ f) e.symm) ≫ adj.counit := by
  subst e
  simp [Adjunction.ofEqRight]

/-- The unit of an adjunction along an equality of right adjoints. -/
theorem unit_ofEqRight {a b : B} {f : a ⟶ b} {g g' : b ⟶ a} (e : g = g') (adj : f ⊣ g) :
    (adj.ofEqRight e).unit = adj.unit ≫ eqToHom (congrArg (f ≫ ·) e) := by
  subst e
  simp [Adjunction.ofEqRight]

end PlanarPivotal

/-- The biadjoint pair of a 1-morphism and its dual. -/
def PlanarPivotal.biadjunction (P : PlanarPivotal B) (f : a ⟶ b) :
    Biadjunction f (P.dual f) :=
  ⟨(P.adj (P.dual f)).ofEqRight (P.dual_dual f), P.adj f⟩

/-- A biadjoint pair is compatible with a planar pivotal structure when both of its adjunctions
are those of the structure. -/
def Biadjunction.IsPivotal (P : PlanarPivotal B) {f : a ⟶ b} {g : b ⟶ a}
    (β : Biadjunction f g) : Prop :=
  ∃ (h₁ : P.dual f = g) (h₂ : P.dual g = f),
    (P.adj f).ofEqRight h₁ = β.rightAdj ∧ (P.adj g).ofEqRight h₂ = β.leftAdj

variable (P : PlanarPivotal B)

/-- The pair of a 1-morphism and its dual is compatible. -/
theorem PlanarPivotal.isPivotal_biadjunction (f : a ⟶ b) : (P.biadjunction f).IsPivotal P :=
  ⟨rfl, P.dual_dual f, rfl, rfl⟩

/-- The adjunction of a composite is the composite of the adjunctions. -/
theorem PlanarPivotal.ofEqRight_adj_comp {f : a ⟶ b} {g : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}
    (h : P.dual f = g) (h₂ : P.dual f₂ = g₂) (h₁₂ : P.dual (f ≫ f₂) = g₂ ≫ g) :
    (P.adj (f ≫ f₂)).ofEqRight h₁₂ =
      ((P.adj f).ofEqRight h).comp ((P.adj f₂).ofEqRight h₂) := by
  subst h h₂
  ext
  · exact (PlanarPivotal.unit_ofEqRight _ _).trans (P.unit_comp f f₂)
  · exact (PlanarPivotal.counit_ofEqRight _ _).trans (P.counit_comp f f₂)

namespace PlanarPivotal

/-- The chosen adjunction on an identity is the identity adjunction. -/
theorem ofEqRight_adj_id (X : B) :
    (P.adj (𝟙 X)).ofEqRight (P.dual_id X) = Bicategory.Adjunction.id X := by
  ext
  · exact (unit_ofEqRight _ _).trans (P.unit_id X)
  · exact (counit_ofEqRight _ _).trans (P.counit_id X)

theorem isPivotal_id (X : B) : (Biadjunction.id X).IsPivotal P :=
  ⟨P.dual_id X, P.dual_id X, P.ofEqRight_adj_id X, P.ofEqRight_adj_id X⟩

/-- The trace of the identity of a 1-morphism is the target loop of its biadjoint pair. -/
theorem rightTrace_id_eq_targetLoop (f : a ⟶ b) :
    P.rightTrace (𝟙 f) = (P.biadjunction f).targetLoop := by
  simp [rightTrace, Biadjunction.targetLoop, PlanarPivotal.biadjunction, unit_ofEqRight]

/-- The trace of the identity of the dual is the source loop of the biadjoint pair. -/
theorem rightTrace_id_dual (f : a ⟶ b) :
    P.rightTrace (𝟙 (P.dual f)) = (P.biadjunction f).sourceLoop := by
  simp [rightTrace, Biadjunction.sourceLoop, PlanarPivotal.biadjunction, counit_ofEqRight,
    P.adj_unit_congr (P.dual_dual f)]

end PlanarPivotal

namespace Biadjunction.IsPivotal

variable {P} {f f' : a ⟶ b} {g g' : b ⟶ a} {β : Biadjunction f g} {β' : Biadjunction f' g'}

/-- The opposite of a compatible pair is compatible. -/
theorem symm (h : β.IsPivotal P) : β.symm.IsPivotal P := by
  obtain ⟨h₁, h₂, hr, hl⟩ := h
  exact ⟨h₂, h₁, hl, hr⟩

/-- Compatible pairs compose. -/
theorem comp {f₂ : b ⟶ c} {g₂ : c ⟶ b} {γ : Biadjunction f₂ g₂} (h : β.IsPivotal P)
    (h' : γ.IsPivotal P) : (β.comp γ).IsPivotal P := by
  obtain ⟨h₁, h₂, hr, hl⟩ := h
  obtain ⟨h₁', h₂', hr', hl'⟩ := h'
  refine ⟨by rw [P.dual_comp, h₁, h₁'], by rw [P.dual_comp, h₂, h₂'], ?_, ?_⟩
  · rw [P.ofEqRight_adj_comp h₁ h₁', hr, hr']
    rfl
  · rw [P.ofEqRight_adj_comp h₂' h₂, hl, hl']
    rfl

/-- **The rotation between compatible pairs is the identity.** -/
theorem rotate_eq (h : β.IsPivotal P) (h' : β'.IsPivotal P) (φ : f ⟶ f') :
    rotate β β' φ = φ := by
  obtain ⟨h₁, h₂, hr, hl⟩ := h
  obtain ⟨h₁', h₂', hr', hl'⟩ := h'
  subst h₁ h₁'
  rw [rotate_apply, ← hr, ← hr', ← hl, ← hl', conjugateEquiv_ofEqRight]
  show _ ≫ conjugateEquiv _ _ (conjugateEquiv (P.adj f') (P.adj f) φ) ≫ _ = _
  rw [P.mate_eq φ, Equiv.apply_symm_apply]
  simp

end Biadjunction.IsPivotal

end CategoryTheory.Bicategory
