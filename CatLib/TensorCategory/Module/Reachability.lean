/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:23:29 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SubquotientImageFiniteness
public import CatLib.TensorCategory.Module.ExactActionProjectives

/-! # Reachability in exact module categories (EGNO 7.6.6)

The relation uses arbitrary simple subquotients, including composition
factors which need not occur in the top or socle. Acting by a projective
presentation of the unit splits the inclusion in such a presentation.
The resulting quotient of a translate can be reversed by adjunction.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {M : Type*} [Category* M] [Abelian M]

/-- Every factor of a composition series has a subquotient presentation. -/
theorem ObjectCompositionSeries.isSubquotientOf_of_mem_factors {X : M}
    (s : ObjectCompositionSeries X) {i : SimpleClass M} (hi : i ∈ s.factors) :
    IsSubquotientOf i.rep X := by
  induction s with
  | zero _ => simp [ObjectCompositionSeries.factors] at hi
  | snoc S h _ _ ih =>
    have := h.mono_f
    have := h.epi_g
    rcases Multiset.mem_cons.mp hi with eq | hprev
    · subst i
      exact ⟨_, 𝟙 _, S.g ≫ (SimpleClass.repOfIso S.X₃).inv, inferInstance, inferInstance⟩
    · exact (ih hprev).trans ⟨_, S.f, 𝟙 _, inferInstance, inferInstance⟩

/-- Simple subquotients are precisely the composition factors, with no
requirement that a particular filtration be chosen. -/
theorem ObjectCompositionSeries.mem_factors_iff_isSubquotientOf (k : Type*) [Field k]
    [Linear k M] [LocallyFinite k M] {X : M} (s : ObjectCompositionSeries X)
    (i : SimpleClass M) : i ∈ s.factors ↔ IsSubquotientOf i.rep X :=
  ⟨s.isSubquotientOf_of_mem_factors, fun h => by simpa using s.mem_factors_of_subquotient k h⟩

/-- The relation on simple classes in EGNO 7.6.6. -/
def ActionReachable (C : Type*) [Category* C] [MonoidalCategory C] [MonoidalLeftAction C M]
    (i j : SimpleClass M) : Prop :=
  ∃ L : C, IsSubquotientOf j.rep (L ⊙ₗ i.rep)

variable {C : Type*} [Category* C] [MonoidalCategory C] [MonoidalLeftAction C M]
    {i j l : SimpleClass M}

/-- The unit action witnesses reflexivity. -/
theorem ActionReachable.refl (i : SimpleClass M) : ActionReachable C i i :=
  ⟨𝟙_ C, i.rep, (λₗ[C] i.rep).inv, 𝟙 _, inferInstance, inferInstance⟩

/-- Any quotient of a translate is in particular a subquotient. -/
theorem ActionReachable.of_epi {L : C} (f : L ⊙ₗ i.rep ⟶ j.rep) [Epi f] :
    ActionReachable C i j :=
  ⟨L, _, 𝟙 _, f, inferInstance, inferInstance⟩

variable [RigidCategory C]

/-- Translating the first presentation and composing subquotients proves transitivity. -/
theorem ActionReachable.trans (ij : ActionReachable C i j) (jl : ActionReachable C j l) :
    ActionReachable C i l := by
  obtain ⟨A, S, f, p, mf, ep⟩ := ij
  obtain ⟨B, hb⟩ := jl
  obtain ⟨_, _⟩ := actionLeft_exact (M := M) B
  exact ⟨B ⊗ A, hb.trans ⟨B ⊙ₗ S, (actionLeft M B).map f ≫ (αₗ B A i.rep).inv,
    (actionLeft M B).map p, inferInstance, inferInstance⟩⟩

variable (k : Type*) [Field k] [Abelian C] [Linear k C] [Linear k M]
    [EnoughProjectives C] [LinearModuleCategory C M k]
    (h : IsExactModuleAction C M)

include k h

/-- A subquotient of a translate is the quotient of another translate.
This stronger statement does not require either module object to be simple. -/
theorem IsSubquotientOf.exists_translate_epi {X Y : M} {L : C}
    (sub : IsSubquotientOf Y (L ⊙ₗ X)) :
    ∃ (A : C) (f : A ⊙ₗ X ⟶ Y), Epi f := by
  obtain ⟨S, i, p, mi, ep⟩ := sub
  let P := Projective.over (𝟙_ C)
  let r := projectiveActionSplitMono h P i
  have : Epi r.retraction := epi_of_epi_fac r.id
  have := (actionLeft_exact (M := M) P).2
  exact ⟨P ⊗ L, (αₗ P L X).hom ≫ r.retraction ≫ (actionLeft M P).map p ≫
    (actionRight C Y).map (Projective.π (𝟙_ C)) ≫ (λₗ[C] Y).hom, inferInstance⟩

/-- The quotient description, deduced from the full subquotient relation. -/
theorem ActionReachable.exists_translate_epi (ij : ActionReachable C i j) :
    ∃ (L : C) (f : L ⊙ₗ i.rep ⟶ j.rep), Epi f := by
  obtain ⟨L, sub⟩ := ij
  exact sub.exists_translate_epi k h

/-- The mate of a nonzero quotient of a translate embeds the original
simple in a translate of the target. -/
theorem ActionReachable.symm (ij : ActionReachable C i j) : ActionReachable C j i := by
  obtain ⟨L, f, ep⟩ := ij.exists_translate_epi k h
  let a := actionDualAdjunction M (ᘁL) L
  let g := a.homEquiv i.rep j.rep f
  have nz : g ≠ 0 := by
    intro z
    have eq := (a.homEquiv i.rep j.rep).symm_apply_apply f
    change (a.homEquiv i.rep j.rep).symm g = f at eq
    rw [z, Adjunction.homEquiv_counit, Functor.map_zero, zero_comp] at eq
    exact Simple.not_isZero _ (IsZero.of_epi_eq_zero f eq.symm)
  exact ⟨ᘁL, i.rep, g, 𝟙 _, mono_of_nonzero_from_simple nz, inferInstance⟩

/-- EGNO 7.6.6. The setoid used to index the components of an exact module category. -/
def actionOrbitSetoid : Setoid (SimpleClass M) where
  r := ActionReachable C
  iseqv := ⟨ActionReachable.refl, fun h' => h'.symm k h, fun h₁ h₂ => h₁.trans h₂⟩

end CatLib
