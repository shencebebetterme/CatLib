/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Abelian.Recognition
public import CatLib.CategoryTheory.Abelian.SeriesCriteria
/-
The opposite of a finite linear abelian category is a finite linear abelian category, and
left exact linear functors out of a finite linear abelian category have left adjoints.
-/
public import CatLib.CategoryTheory.Abelian.Injectives
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Adjunction.Opposites
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites

@[expose] public section
open CatLib
/-! # The opposite of a finite linear abelian category -/

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u₂ u

namespace CatLib.TensorCategory

section Linear

variable (k : Type*) [Semiring k] (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M]

/-- The opposite of a `k`-linear category is `k`-linear: the scalars act on a morphism of
the opposite category through the morphism that it reverses. -/
@[reducible]
def opLinear : Linear k Mᵒᵖ where
  homModule X Y := AddEquiv.module k { opEquiv X Y with map_add' := fun _ _ => rfl }
  smul_comp _ _ _ r f g := Quiver.Hom.unop_inj (Linear.comp_smul _ _ _ g.unop r f.unop)
  comp_smul _ _ _ f r g := Quiver.Hom.unop_inj (Linear.smul_comp _ _ _ r g.unop f.unop)

attribute [local instance] opLinear

variable {M} in
/-- The opposite of a linear functor is linear. -/
theorem op_linear {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear k N] (F : M ⥤ N)
    [F.Additive] [F.Linear k] : F.op.Linear k :=
  ⟨fun f r => Quiver.Hom.unop_inj (F.map_smul r f.unop)⟩

end Linear

section Simple

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- In an abelian category a simple object is simple in the opposite category: a nonzero
epimorphism out of a simple object is an isomorphism. -/
theorem simple_op_of_simple (X : C) [Simple X] : Simple (op X) :=
  ⟨fun {Z} f _ => by
    refine ⟨fun hf h0 => id_nonzero X ?_, fun hf => ?_⟩
    · have h1 : 𝟙 (op X) = 0 :=
        calc 𝟙 (op X) = inv f ≫ f := (IsIso.inv_hom_id f).symm
          _ = inv f ≫ 0 := congrArg (inv f ≫ ·) h0
          _ = 0 := comp_zero
      exact Quiver.Hom.op_inj h1
    · have h1 : f.unop ≠ 0 := fun h => hf (Quiver.Hom.unop_inj h)
      have := isIso_of_epi_of_nonzero h1
      exact (isIso_unop_iff f).1 this⟩

/-- In an abelian category the object underlying a simple object of the opposite category
is simple. -/
theorem simple_unop_of_simple (X : Cᵒᵖ) [Simple X] : Simple (unop X) :=
  simple_of_cosimple (unop X) fun {Z} f _ => by
    have h := Simple.mono_isIso_iff_nonzero (X := X) f.op
    rw [isIso_op_iff] at h
    exact h.trans ⟨fun h0 h1 => h0 (by rw [h1]; rfl), fun h0 h1 => h0 (Quiver.Hom.op_inj h1)⟩

/-- In an abelian category an object of finite length has finite length in the opposite
category: a Jordan–Hölder series read backwards. -/
theorem _root_.CatLib.HasFiniteLength.op {X : C} (h : HasFiniteLength X) : HasFiniteLength (op X) := by
  obtain ⟨s⟩ := h
  induction s with
  | zero hz => exact HasFiniteLength.zero _ hz.op
  | snoc S ex simple _ ih =>
    have : Simple S.op.X₁ := simple_op_of_simple S.X₃
    exact (hasFiniteLength_iff_of_shortExact ex.op).2 ⟨HasFiniteLength.of_simple _, ih⟩

end Simple

section Finite

variable (k : Type w) [Field k] (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M]

attribute [local instance] opLinear

/-- The opposite of a finite linear abelian category is a finite linear abelian
category. -/
theorem _root_.CatLib.AdmitsFiniteAbelian.op_of_enoughInjectives [AdmitsFiniteAbelian k M]
    [EnoughInjectives M] : AdmitsFiniteAbelian k Mᵒᵖ := by
  let := AdmitsLocallyFinite.toAbelian k M
  have : LocallyFinite k Mᵒᵖ := {
    hom_finite X Y :=
      have := AdmitsLocallyFinite.finite_hom (k := k) (unop Y) (unop X)
      Module.Finite.equiv (AddEquiv.linearEquiv k { opEquiv X Y with map_add' := fun _ _ => rfl }).symm
    finite_length X := (AdmitsLocallyFinite.hasFiniteLength (k := k) (unop X)).op }
  obtain ⟨n, S, hS, hall⟩ := AdmitsFiniteAbelian.simple_representatives (k := k) (C := M)
  refine (AdmitsLocallyFinite.ofExisting k).finite_of_representatives inferInstance
    ⟨n, fun i => Opposite.op (S i), fun i => simple_op_of_simple (S i), ?_⟩
  intro X hX
  obtain ⟨i, ⟨e⟩⟩ := hall (unop X) (simple_unop_of_simple X)
  exact ⟨i, ⟨e.op.symm⟩⟩

/-- The dual adjoint functor theorem for finite linear abelian categories: an additive,
`k`-linear functor that preserves finite limits, from a finite linear abelian category to
a linear category with finite limits and finite-dimensional morphism spaces, has a left
adjoint. -/
theorem _root_.CatLib.AdmitsFiniteAbelian.isRightAdjoint_of_enoughInjectives
    [AdmitsFiniteAbelian k M] [EnoughInjectives M]
    {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear k N] [HasFiniteLimits N]
    (F : M ⥤ N) [F.Additive] [F.Linear k] [PreservesFiniteLimits F]
    (hN : ∀ X Y : N, Module.Finite k (X ⟶ Y)) : F.IsRightAdjoint := by
  have := AdmitsFiniteAbelian.op_of_enoughInjectives k M
  have := op_linear k F
  have hN' : ∀ X Y : Nᵒᵖ, Module.Finite k (X ⟶ Y) := fun X Y =>
    have := hN (unop Y) (unop X)
    Module.Finite.equiv (AddEquiv.linearEquiv k { opEquiv X Y with map_add' := fun _ _ => rfl }).symm
  have := preservesFiniteColimits_op F
  have h : F.op.IsLeftAdjoint :=
    AdmitsFiniteAbelian.isLeftAdjoint_of_preservesFiniteColimits F.op hN'
  exact ⟨_, ⟨(Adjunction.ofIsLeftAdjoint F.op).unop⟩⟩

end Finite

section SmallScalars

variable (k : Type v) [Field k] (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M]

attribute [local instance] opLinear

/-- The opposite of a finite linear abelian category is a finite linear abelian
category. -/
theorem _root_.CatLib.AdmitsFiniteAbelian.op [AdmitsFiniteAbelian k M] : AdmitsFiniteAbelian k Mᵒᵖ := by
  have hinj : EnoughInjectives M := AdmitsFiniteAbelian.enoughInjectives k M
  exact AdmitsFiniteAbelian.op_of_enoughInjectives k M

/-- The dual adjoint functor theorem for finite linear abelian categories: an additive,
`k`-linear functor that preserves finite limits, from a finite linear abelian category to
a linear category with finite limits and finite-dimensional morphism spaces, has a left
adjoint. -/
theorem _root_.CatLib.AdmitsFiniteAbelian.isRightAdjoint_of_preservesFiniteLimits [AdmitsFiniteAbelian k M]
    {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear k N] [HasFiniteLimits N]
    (F : M ⥤ N) [F.Additive] [F.Linear k] [PreservesFiniteLimits F]
    (hN : ∀ X Y : N, Module.Finite k (X ⟶ Y)) : F.IsRightAdjoint := by
  have := AdmitsFiniteAbelian.enoughInjectives k M
  exact AdmitsFiniteAbelian.isRightAdjoint_of_enoughInjectives k M F hN

end SmallScalars

end CatLib.TensorCategory
