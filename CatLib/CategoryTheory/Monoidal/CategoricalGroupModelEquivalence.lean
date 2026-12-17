/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:58:02 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CategoricalGroupModelFunctor
public import CatLib.GroupTheory.CategoricalGroupCohomology

/-! # Recovering the group and the module from a monoidal equivalence

The right whiskering of a scalar is independent of the other factor.
Naturality of the tensor comparison therefore makes the scalar map the same
at every degree. Left whiskering then enforces equivariance. The associativity
diagram gives precisely the cohomology condition in the corrected EGNO 2.11.5.
-/

@[expose] public section
noncomputable section
namespace CatLib.CategoricalGroupModel

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe u

section Functor

variable {G H A B : Type*} [Group G] [Group H] [CommGroup A] [CommGroup B]
  {ρ : G →* MulAut A} {σ : H →* MulAut B}
  {ω : G → G → G → A} {η : H → H → H → B}
  {hω : IsTwistedThreeCocycle ρ ω} {hη : IsTwistedThreeCocycle σ η}

local notation "C" => CategoricalGroupModel ρ ω hω

variable (F : CategoricalGroupModel ρ ω hω ⥤ CategoricalGroupModel σ η hη)

/-- The map on scalars obtained by applying the functor to endomorphisms of `X`. -/
def coefficientAt (X : C) : A →* B where
  toFun a := (F.map (show X ⟶ X from ⟨rfl, a⟩)).scalar
  map_one' := congrArg Hom.scalar (F.map_id X)
  map_mul' a b := congrArg Hom.scalar
    (F.map_comp (show X ⟶ X from ⟨rfl, a⟩) (show X ⟶ X from ⟨rfl, b⟩))

/-- The homomorphism on automorphisms of the tensor unit. -/
def coefficientHom : A →* B := coefficientAt F (𝟙_ C)

variable [F.LaxMonoidal]

/-- Unit and tensor comparisons force the map on degrees to be multiplicative. -/
def degreeHom : G →* H where
  toFun a := (F.obj ⟨a⟩).degree
  map_one' := (congrArg degree (ε F).eq).symm
  map_mul' a b := (congrArg degree (μ F ⟨a⟩ ⟨b⟩).eq).symm

/-- The tensor comparison with `X` transports the scalar action at the unit to `X`. -/
theorem coefficientAt_eq (X : C) : coefficientAt F X = coefficientHom F := by
  ext a
  let p : 𝟙_ C ⟶ 𝟙_ C := ⟨rfl, a⟩
  have e := congrArg Hom.scalar (μ_natural_left F p X)
  rw [scalar_comp, scalar_whiskerRight, scalar_comp, mul_comm] at e
  have c : coefficientAt F (𝟙_ C ⊗ X) a = coefficientHom F a :=
    (mul_left_cancel e).symm
  rw [(λ_ X).hom.eq] at c
  exact c

/-- The same coefficient homomorphism describes the functor on every arrow. -/
theorem map_scalar {X Y : C} (p : X ⟶ Y) :
    (F.map p).scalar = coefficientHom F p.scalar := by
  obtain rfl := p.eq
  exact DFunLike.congr_fun (coefficientAt_eq F X) p.scalar

/-- Left whiskering recovers the action of the degree group on the coefficients. -/
theorem coefficientHom_equivariant (g : G) (a : A) :
    coefficientHom F (ρ g a) = σ (degreeHom F g) (coefficientHom F a) := by
  let p : 𝟙_ C ⟶ 𝟙_ C := ⟨rfl, a⟩
  have e := congrArg Hom.scalar (μ_natural_right F ⟨g⟩ p)
  simp only [scalar_comp, scalar_whiskerLeft, map_scalar] at e
  rw [mul_comm] at e
  exact (mul_left_cancel e).symm

/-- The extracted homomorphisms determine the underlying functor exactly. -/
theorem eq_functor : F = functor hω hη (degreeHom F) (coefficientHom F) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro X Y p
  apply Hom.ext
  change (F.map p).scalar = 1 * (coefficientHom F p.scalar * 1)
  rw [map_scalar, one_mul, mul_one]

/-- The two-cochain of tensor comparison scalars. -/
def tensorator (a b : G) : B := (μ F ⟨a⟩ ⟨b⟩).scalar

/-- The associativity square becomes the multiplicative twisted coboundary formula. -/
theorem tensorator_gauge (a b c : G) :
    coefficientHom F (ω a b c) = η (degreeHom F a) (degreeHom F b) (degreeHom F c) *
      twistedCoboundary (σ.comp (degreeHom F)) (tensorator F) a b c := by
  let j := tensorator F
  let f := degreeHom F
  have e := congrArg Hom.scalar (Functor.LaxMonoidal.associativity F ⟨a⟩ ⟨b⟩ ⟨c⟩)
  simp only [scalar_comp, scalar_whiskerLeft, scalar_whiskerRight, scalar_associator,
    map_scalar] at e
  change j a b * (j (a*b) c * coefficientHom F (ω a b c)) =
    η (f a) (f b) (f c) * (σ (f a) (j b c) * j a (b*c)) at e
  rw [twistedCoboundary, MonoidHom.comp_apply, ← mul_div_assoc, eq_div_iff_mul_eq', ← e]
  change coefficientHom F (ω a b c) * (j (a*b) c * j a b) = _
  ac_rfl

end Functor

variable {G H A B : Type u} [Group G] [Group H] [CommGroup A] [CommGroup B]
  {ρ : G →* MulAut A} {σ : H →* MulAut B}
  {ω : G → G → G → A} {η : H → H → H → B}
  (hω : IsTwistedThreeCocycle ρ ω) (hη : IsTwistedThreeCocycle σ η)

/-- A monoidal equivalence induces an isomorphism of the cohomological data. -/
theorem equivalentClasses_of_equivalence
    (E : CategoricalGroupModel ρ ω hω ≌ CategoricalGroupModel σ η hη) [E.functor.Monoidal] :
    EquivalentCategoricalGroupClasses ρ σ hω.cohomologyClass hη.cohomologyClass := by
  let F := E.functor
  have bij := (isEquivalence_iff hω hη (degreeHom F) (coefficientHom F)).mp
    (eq_functor F ▸ E.isEquivalence_functor)
  apply (hω.equivalentCategoricalGroupClasses_iff hη).mpr
  exact ⟨MulEquiv.ofBijective (degreeHom F) bij.1,
    MulEquiv.ofBijective (coefficientHom F) bij.2, coefficientHom_equivariant F,
    tensorator F, tensorator_gauge F⟩

/-- Corrected EGNO 2.11.5 for arbitrary skeletal models. Monoidal equivalence
means exactly equivalence of the triples, allowing the two groups and the
coefficient actions to vary. -/
theorem equivalent_iff :
    (∃ E : CategoricalGroupModel ρ ω hω ≌ CategoricalGroupModel σ η hη,
      Nonempty E.functor.Monoidal) ↔
      EquivalentCategoricalGroupClasses ρ σ hω.cohomologyClass hη.cohomologyClass := by
  constructor
  · rintro ⟨E, ⟨m⟩⟩
    exact equivalentClasses_of_equivalence hω hη E
  · intro e
    obtain ⟨f, φ, compat, j, hj⟩ := (hω.equivalentCategoricalGroupClasses_iff hη).mp e
    exact ⟨equivalence hω hη f φ, ⟨monoidalEquivalence hω hη f φ compat hj⟩⟩

end CatLib.CategoricalGroupModel
