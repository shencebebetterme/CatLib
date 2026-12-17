/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:28:32 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Finite
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic

/-! # Separating two families of projective presentations

Suppose each simple is a quotient of a projective from one of two
Serre classes. The construction of projective presentations in §1.8
can keep the two classes separate. This is the first step of EGNO 7.6.7.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory Limits
open scoped ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {M : Type*} [Category* M] [Abelian M] (S T : ObjectProperty M)

/-- A projective presentation with its source grouped into two blocks. -/
def HasSeparatedPresentation (X : M) : Prop :=
  ∃ (A B : M) (_ : Projective A) (_ : Projective B) (_ : S A) (_ : T B)
    (p : A ⊞ B ⟶ X), Epi p

namespace HasSeparatedPresentation

variable {S T} {X : M}

theorem swap (p : HasSeparatedPresentation S T X) : HasSeparatedPresentation T S X := by
  obtain ⟨A, B, _, _, a, b, p, _⟩ := p
  exact ⟨B, A, inferInstance, inferInstance, b, a, (biprod.braiding B A).hom ≫ p, inferInstance⟩

/-- Append a projective presentation of the last factor to the second block. -/
theorem snoc [T.IsSerreClass] {K : ShortComplex M} (e : K.ShortExact)
    (p : HasSeparatedPresentation S T K.X₁) (q : ProjectivePresentation K.X₃) (hq : T q.p) :
    HasSeparatedPresentation S T K.X₂ := by
  obtain ⟨A, B, _, _, a, b, f, _⟩ := p
  let t := presentationOfShortExact K e { p := A ⊞ B, f := f } q
  exact ⟨A, B ⊞ q.p, inferInstance, inferInstance, a, T.prop_biprod b hq,
    (biprod.associator A B q.p).inv ≫ t.f, epi_comp _ t.f⟩

end HasSeparatedPresentation

variable [S.IsSerreClass] [T.IsSerreClass]

/-- Apply the short exact sequence construction at each step of a composition series. -/
theorem HasFiniteLength.separatedPresentation
    (cover : ∀ (U : M) [Simple U], ∃ p : ProjectivePresentation U, S p.p ∨ T p.p)
    {X : M} (finite : HasFiniteLength X) : HasSeparatedPresentation S T X := by
  obtain ⟨s⟩ := finite
  induction s with
  | zero hz =>
    exact ⟨0, 0, inferInstance, inferInstance, S.prop_zero, T.prop_zero, 0,
      ⟨fun f g _ => hz.eq_of_src f g⟩⟩
  | snoc K e _ _ ih =>
    obtain ⟨p, hp | hp⟩ := cover K.X₃
    · exact (ih.swap.snoc e p hp).swap
    · exact ih.snoc e p hp

end CatLib
