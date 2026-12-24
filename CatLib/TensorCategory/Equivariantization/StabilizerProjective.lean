/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 13:16:24 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.Section
public import CatLib.TensorCategory.Equivariantization.StabilizerCentral
public import CatLib.TensorCategory.Equivariantization.StabilizerReciprocity

/-! # Projective stabilizer multiplicities

Burciu–Natale, Lemma 2.4 and Proposition 2.16. A section chooses the
isomorphisms `c g : T g X ≅ X`. The scalar embedding acts on their
inverses, so the factor of the section product acts with weight one.
-/

@[expose] public section
noncomputable section
namespace CatLib.CategoricalGroupAction.StabilizerLift
open CategoryTheory ProjectiveRep

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {G C : Type*} [Group G] [Category.{u} C]
    [CategoricalGroupAction G C] [Abelian C] [Linear k C] [LocallyFinite k C]
    [∀ g : G, (act C g).Linear k] {X : C} [Simple X]
    (σ : (groupExtension k G X).Section) (one : σ 1 = 1)

/-- The multiplier on the stabilizer satisfies the cocycle equation
independently of the equivariant object. -/
theorem stabilizer_cocycle (g h l : simpleStabilizer G X) :
    sectionFactor σ g h * sectionFactor σ (g * h) l =
      sectionFactor σ h l * sectionFactor σ g (h * l) :=
  sectionFactor_cocycle σ (groupExtension_central k G X) g h l

/-- Burciu–Natale, Lemma 2.4. Use any normalized section to turn
`Hom(X, U(Y))` into an object of the projective representation category. -/
def projectiveMultiplicity (Y : EquivariantObject G C) : ProjectiveRep (sectionFactor σ) :=
  ofSection σ one (multiplicityRepresentation k X Y)
    (multiplicityRepresentation_scalar k X Y)

/-- Equation (2.8), with the lift carrying the chosen isomorphism. -/
theorem projectiveMultiplicity_apply (Y : EquivariantObject G C)
    (g : simpleStabilizer G X) (v : X ⟶ Y.obj) :
    (projectiveMultiplicity σ one Y).ρ g v =
      (σ g).iso.inv ≫ (act C (σ g).g).map v ≫ (Y.u (σ g).g).hom :=
  multiplicityRepresentation_apply k X Y (σ g) v

variable [Finite G] {Y : EquivariantObject G C} [Simple Y] {f : X ⟶ Y.obj}

/-- Proposition 2.16 in projective coordinates. The comparison sends
an equivariant arrow to postcomposition on the chosen multiplicity space. -/
def projectiveHomEquiv (hf : f ≠ 0) (Z : EquivariantObject G C) :
    (Y ⟶ Z) ≃ₗ[k] (projectiveMultiplicity σ one Y ⟶ projectiveMultiplicity σ one Z) :=
  (multiplicityHomEquiv k (Y := Y) hf Z).trans
    (sectionHomEquiv σ one _ (multiplicityRepresentation_scalar k X Y)
      _ (multiplicityRepresentation_scalar k X Z))

@[simp] theorem projectiveHomEquiv_apply (hf : f ≠ 0) {Z : EquivariantObject G C}
    (p : Y ⟶ Z) (t : X ⟶ Y.obj) :
    (projectiveHomEquiv σ one (Y := Y) hf Z p).hom.hom t = t ≫ p.hom := rfl

/-- The two categorical Hom spaces have equal dimension for any
normalized lifts, with no assumption on the group order. -/
theorem projective_multiplicity (hf : f ≠ 0) (Z : EquivariantObject G C) :
    Module.finrank k (Y ⟶ Z) = Module.finrank k
      (projectiveMultiplicity σ one Y ⟶ projectiveMultiplicity σ one Z) :=
  (projectiveHomEquiv σ one (Y := Y) hf Z).finrank_eq

/-- The constituent criterion of Proposition 2.16 in both categories.
A mono gives an injective map on multiplicity vectors. In the reverse
direction, simplicity of `Y` suffices once the lift is nonzero. -/
theorem exists_mono_iff_projective (hf : f ≠ 0) (Z : EquivariantObject G C) :
    (∃ p : Y ⟶ Z, Mono p) ↔
      ∃ q : projectiveMultiplicity σ one Y ⟶ projectiveMultiplicity σ one Z, Mono q := by
  let e := projectiveHomEquiv σ one (Y := Y) hf Z
  constructor
  · rintro ⟨p, hp⟩
    have : Mono p.hom := (EquivariantObject.forget G C).map_mono p
    refine ⟨e p, ⟨?_⟩⟩
    intro W a b h
    apply ProjectiveRep.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    apply (cancel_mono p.hom).mp
    exact congrArg (fun q : W ⟶ projectiveMultiplicity σ one Z => q.hom.hom v) h
  · rintro ⟨q, hq⟩
    refine ⟨e.symm q, mono_of_nonzero_from_simple ?_⟩
    intro hz
    have h : q = 0 := (map_eq_zero_iff e.symm e.symm.injective).mp hz
    have hid : 𝟙 (projectiveMultiplicity σ one Y) = 0 :=
      (cancel_mono q).mp (by rw [h, Limits.comp_zero, Limits.comp_zero])
    exact hf (congrArg (fun r : projectiveMultiplicity σ one Y ⟶
      projectiveMultiplicity σ one Y => r.hom.hom f) hid)

end CatLib.CategoricalGroupAction.StabilizerLift
