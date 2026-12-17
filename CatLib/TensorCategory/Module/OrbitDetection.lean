/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:48:31 +08:00
-/
module

public import CatLib.TensorCategory.Module.Components

/-! # Detecting endomorphisms of the identity on simple objects

A module endomorphism which acts by a scalar on a simple acts by the same
scalar on every object of its orbit. The extension step uses projective
presentations built from translates of simples. Mere naturality on simple
objects would not in general detect an endomorphism of a nonsemisimple object.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleFunctor

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Abelian M]
    [MonoidalLeftAction C M] {k : Type*} [Field k] [Linear k M]
    (a : End (ModuleFunctor.id C M)) {r : k}

private theorem scalar_of_epi {X Y : M} (f : X ⟶ Y) [Epi f]
    (hx : a.asHom.hom.app X = r • 𝟙 X) : a.asHom.hom.app Y = r • 𝟙 Y := by
  apply (cancel_epi f).mp
  have nat : f ≫ a.asHom.hom.app Y = a.asHom.hom.app X ≫ f := a.asHom.hom.naturality f
  erw [nat, hx, Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]

private theorem scalar_biprod {X Y : M}
    (hx : a.asHom.hom.app X = r • 𝟙 X) (hy : a.asHom.hom.app Y = r • 𝟙 Y) :
    a.asHom.hom.app (X ⊞ Y) = r • 𝟙 (X ⊞ Y) := by
  have eq {Z : M} (hz : a.asHom.hom.app Z = r • 𝟙 Z) (f : Z ⟶ X ⊞ Y) :
      f ≫ a.asHom.hom.app (X ⊞ Y) = f ≫ (r • 𝟙 (X ⊞ Y)) := by
    have nat : f ≫ a.asHom.hom.app (X ⊞ Y) = a.asHom.hom.app Z ≫ f := a.asHom.hom.naturality f
    erw [nat, hz, Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]
  exact biprod.hom_ext' _ _ (eq hx biprod.inl) (eq hy biprod.inr)

variable [Abelian C] [Linear k C] [LinearModuleCategory C M k]

/-- The module condition determines the endomorphism on every translate. -/
theorem scalar_translate {X : M} (hx : a.asHom.hom.app X = r • 𝟙 X) (L : C) :
    a.asHom.hom.app (L ⊙ₗ X) = r • 𝟙 (L ⊙ₗ X) := by
  have eq := a.asHom.comm L X
  erw [id_lineator, Category.id_comp, Category.comp_id] at eq
  refine eq.trans ?_
  change (actionLeft M L).map (a.asHom.hom.app X) = _
  erw [hx, Functor.map_smul, (actionLeft M L).map_id]
  rfl

variable [RigidCategory C] [EnoughProjectives C] (h : IsExactModuleAction C M)

/-- First pass to the other simples in the orbit by taking quotients of translates. -/
theorem scalar_simple_of_orbit {i j : SimpleClass M}
    (hi : a.asHom.hom.app i.rep = r • 𝟙 i.rep)
    (eq : Quotient.mk (actionOrbitSetoid k h) i = Quotient.mk (actionOrbitSetoid k h) j) :
    a.asHom.hom.app j.rep = r • 𝟙 j.rep := by
  have reach : ActionReachable C i j := Quotient.exact eq
  obtain ⟨L, p, ep⟩ := reach.exists_translate_epi k h
  exact scalar_of_epi a p (scalar_translate a hi L)

/-- A scalar on the orbit of a simple lifts to a projective presentation of
each object supported in that orbit. The projective presenting a simple
factor `U` is the translate `P ⊙ U` for any projective `P` over the unit. -/
theorem scalar_presentation_of_orbit {i : SimpleClass M}
    (hi : a.asHom.hom.app i.rep = r • 𝟙 i.rep)
    {X : M} (hx : actionComponent k h (Quotient.mk _ i) X) :
    ∃ p : ProjectivePresentation X, a.asHom.hom.app p.p = r • 𝟙 p.p := by
  obtain ⟨s⟩ := LocallyFinite.finite_length (k := k) X
  induction s with
  | zero z =>
    exact ⟨{ p := _, f := 𝟙 _, projective := z.projective }, z.eq_of_src _ _⟩
  | snoc S ex simple prev ih =>
    obtain ⟨h₁, h₃⟩ := ((actionComponent k h (Quotient.mk _ i)).prop_iff_of_shortExact ex).mp hx
    obtain ⟨p, hp⟩ := ih h₁
    let j := SimpleClass.of S.X₃
    let e : j.rep ≅ S.X₃ := SimpleClass.repOfIso S.X₃
    have eq : Quotient.mk (actionOrbitSetoid k h) j = Quotient.mk _ i :=
      h₃ j ⟨_, 𝟙 _, e.inv, inferInstance, inferInstance⟩
    have hU := scalar_of_epi a e.hom (scalar_simple_of_orbit a h hi eq.symm)
    let P := Projective.over (𝟙_ C)
    let q : ProjectivePresentation S.X₃ := {
      p := P ⊙ₗ S.X₃
      projective := h P inferInstance S.X₃
      f := (actionRight C S.X₃).map (Projective.π (𝟙_ C)) ≫ (λₗ[C] S.X₃).hom
      epi := epi_comp ((actionRight C S.X₃).map (Projective.π (𝟙_ C))) _ }
    exact ⟨presentationOfShortExact S ex p q, scalar_biprod a hp (scalar_translate a hU P)⟩

/-- The value on a single simple detects the transformation on its entire
component, even if that component is not semisimple. -/
theorem scalar_of_orbit {i : SimpleClass M}
    (hi : a.asHom.hom.app i.rep = r • 𝟙 i.rep)
    {X : M} (hx : actionComponent k h (Quotient.mk _ i) X) :
    a.asHom.hom.app X = r • 𝟙 X := by
  obtain ⟨p, hp⟩ := scalar_presentation_of_orbit a h hi hx
  exact scalar_of_epi a p.f hp

end CatLib.ModuleFunctor
