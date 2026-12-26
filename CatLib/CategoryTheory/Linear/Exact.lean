/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Includes results adapted for CatLib from quantum-topology 4934c65.
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Whiskering

/-! # Exact linear functors on preadditive categories

These properties make sense before choosing an abelian structure on the
given additive categories. The variables may live in different universes.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits

namespace CatLib

variable {A B E : Type*} [Category* A] [Category* B] [Category* E]
  [Preadditive A] [Preadditive B] [Preadditive E]

section
variable (k : Type*) [Semiring k] [Linear k A] [Linear k B] [Linear k E]

/-- An additive linear functor preserving finite colimits. -/
def IsRightExactLinear (F : A ⥤ B) : Prop :=
  F.Additive ∧ F.Linear k ∧ PreservesFiniteColimits F

/-- Right exactness and linearity in each variable of a curried functor. -/
def IsRightExactBilinear (F : A ⥤ B ⥤ E) : Prop :=
  (∀ X : A, IsRightExactLinear k (F.obj X)) ∧ ∀ Y : B, IsRightExactLinear k (F.flip.obj Y)

/-- The linear and exact part of a tensor functor, independent of any tensor
structure on its source or target. -/
structure IsFaithfulExactLinear (F : A ⥤ B) : Prop where
  additive : F.Additive
  linear : F.Linear k
  faithful : F.Faithful
  preservesFiniteLimits : PreservesFiniteLimits F
  preservesFiniteColimits : PreservesFiniteColimits F

end

variable {k : Type*} [Semiring k] [Linear k A] [Linear k B] [Linear k E]

/-- The identity functor is right exact linear. -/
theorem isRightExactLinear_id : IsRightExactLinear k (𝟭 A) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- A composite of right exact linear functors is right exact linear. -/
theorem IsRightExactLinear.comp {F : A ⥤ B} {G : B ⥤ E} (hF : IsRightExactLinear k F)
    (hG : IsRightExactLinear k G) : IsRightExactLinear k (F ⋙ G) := by
  obtain ⟨hF₁, hF₂, hF₃⟩ := hF
  obtain ⟨hG₁, hG₂, hG₃⟩ := hG
  exact ⟨inferInstance, inferInstance, comp_preservesFiniteColimits F G⟩

/-- A functor isomorphic to a right exact linear functor is right exact linear. -/
theorem IsRightExactLinear.of_iso {F G : A ⥤ B} (e : F ≅ G) (hF : IsRightExactLinear k F) :
    IsRightExactLinear k G := by
  obtain ⟨hF₁, hF₂, hF₃⟩ := hF
  exact ⟨Functor.additive_of_iso e, Functor.linear_of_iso k e, preservesFiniteColimits_of_natIso e⟩

/-- The inverse of an equivalence whose functor is right exact linear is right exact
linear. -/
theorem IsRightExactLinear.inverse (e : A ≌ B) (h : IsRightExactLinear k e.functor) :
    IsRightExactLinear k e.inverse := by
  obtain ⟨h₁, h₂, -⟩ := h
  have : e.inverse.Additive := e.inverse_additive
  have : PreservesColimitsOfSize.{0, 0} e.inverse := inferInstance
  exact ⟨inferInstance, e.inverseLinear k,
    PreservesFiniteColimits.mk fun J _ _ => inferInstance⟩

/-- A right exact bilinear functor followed by a right exact linear functor is right exact
bilinear. -/
theorem IsRightExactBilinear.postcomp {T : A ⥤ B ⥤ E} (hT : IsRightExactBilinear k T)
    {E' : Type*} [Category* E'] [Preadditive E'] [Linear k E'] {G : E ⥤ E'}
    (hG : IsRightExactLinear k G) :
    IsRightExactBilinear k (T ⋙ (Functor.whiskeringRight B E E').obj G) :=
  ⟨fun X => (hT.1 X).comp hG, fun Y => (hT.2 Y).comp hG⟩

/-- A functor of two variables isomorphic to a right exact bilinear functor is right exact
bilinear. -/
theorem IsRightExactBilinear.of_iso {T T' : A ⥤ B ⥤ E} (e : T ≅ T')
    (hT : IsRightExactBilinear k T) : IsRightExactBilinear k T' :=
  ⟨fun X => (hT.1 X).of_iso (e.app X),
    fun Y => (hT.2 Y).of_iso (((flipFunctor A B E).mapIso e).app Y)⟩

namespace IsFaithfulExactLinear

theorem rightExact {F : A ⥤ B} (h : IsFaithfulExactLinear k F) : IsRightExactLinear k F :=
  ⟨h.additive, h.linear, h.preservesFiniteColimits⟩

theorem of_instances (F : A ⥤ B) [F.Additive] [F.Linear k] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] : IsFaithfulExactLinear k F :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

theorem of_isEquivalence (F : A ⥤ B) [F.Additive] [F.Linear k] [F.IsEquivalence] :
    IsFaithfulExactLinear k F :=
  ⟨inferInstance, inferInstance, inferInstance, ⟨fun _ => inferInstance⟩,
    ⟨fun _ => inferInstance⟩⟩

theorem comp {F : A ⥤ B} {G : B ⥤ E}
    (hF : IsFaithfulExactLinear k F) (hG : IsFaithfulExactLinear k G) :
    IsFaithfulExactLinear k (F ⋙ G) := by
  obtain ⟨ha, hl, hf, hp, hc⟩ := hF
  obtain ⟨ga, gl, gf, gp, gc⟩ := hG
  exact ⟨inferInstance, inferInstance, inferInstance, comp_preservesFiniteLimits F G,
    comp_preservesFiniteColimits F G⟩

end IsFaithfulExactLinear
end CatLib
