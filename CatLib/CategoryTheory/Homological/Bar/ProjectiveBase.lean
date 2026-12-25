/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:59:13 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.ProjectiveClass
public import CatLib.CategoryTheory.Homological.Relative.AbsoluteShift

/-! # Relative and ordinary projectivity over a projective base

It suffices that the induced monad preserve projective objects. In
particular the ordinary Ext comparison at a fixed source requires
projectivity of its underlying object, not semisimplicity of the base.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bar
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe w
variable {C D : Type*} [Category* C] [Category* D] {U : C ⥤ D} {L : D ⥤ C}
  (a : L ⊣ U) [U.Faithful]

include a

/-- A projective object is a summand of a free object on a projective base. -/
theorem retract_projective_free [EnoughProjectives D] (X : C) [Projective X] :
    Nonempty (Retract X (L.obj (Projective.over (U.obj X)))) := by
  let q := (a.homEquiv _ X).symm (Projective.π (U.obj X))
  have : Epi q := by
    constructor
    intro Y f g he
    apply U.map_injective
    apply (cancel_epi (Projective.π (U.obj X))).mp
    have e := congrArg (a.homEquiv _ Y) he
    rw [a.homEquiv_naturality_right, a.homEquiv_naturality_right,
      show a.homEquiv _ _ q = _ from Equiv.apply_symm_apply _ _] at e
    exact e
  exact ⟨⟨Projective.factorThru (𝟙 X) q, q, Projective.factorThru_comp _ _⟩⟩

variable (hp : ∀ Z, Projective Z → Projective (U.obj (L.obj Z)))
include hp

theorem projective_forget [EnoughProjectives D] (X : C) [Projective X] :
    Projective (U.obj X) := by
  let := hp (Projective.over (U.obj X)) inferInstance
  exact ((retract_projective_free a X).some.map U).projective

/-- Relative projectivity and projectivity downstairs together detect
ordinary projectivity. -/
theorem projective_iff_split [EnoughProjectives D] [U.PreservesEpimorphisms] (X : C) :
    Projective X ↔ IsSplitEpi (a.counit.app X) ∧ Projective (U.obj X) := by
  constructor
  · intro h
    exact ⟨split_of_projective a X, projective_forget a hp X⟩
  · rintro ⟨s, p⟩
    let := a.map_projective _ p
    exact (show Retract X (L.obj (U.obj X)) from
      ⟨section_ (a.counit.app X), _, IsSplitEpi.id _⟩).projective

omit [U.Faithful] in
theorem projective_terms [U.PreservesEpimorphisms] (X : C) (p : Projective (U.obj X)) (n : ℕ) :
    Projective (term (U ⋙ L) (n+1) X) := by
  induction n generalizing X with
  | zero => exact a.map_projective _ p
  | succ n ih => exact ih _ (hp _ p)

variable [Abelian C] [Abelian D] [U.Additive] [U.PreservesEpimorphisms]

def ordinaryOfGround (k : Type*) [CommRing k] [Linear k C] [HasExt.{w} C]
    (X Y : C) (p : Projective (U.obj X)) (n : ℕ) :
    relativeExt a X k Y n ≃ₗ[k] Abelian.Ext.{w} X Y n :=
  (resolution a X).absoluteEquiv k Y n (projective_terms a hp X p)

end CatLib.Bar
