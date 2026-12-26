/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.VecG.PointedSystem.
-/
module
public import CatLib.TensorCategory.LocallyFinite.Properties
public import CatLib.TensorCategory.PointedVecG.Properties
public import CatLib.Models.GradedVec.Scalar.PointedSystem

@[expose] public section
open CatLib
/-! # Braided fusion categories with a strict system of invertible representatives -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology

namespace PointedCenter

namespace GroupFamily

universe w v u u₁

variable {k : Type u₁} [Field k] {D : Type u} [Category.{v} D] [MonoidalCategory D]
  [Preadditive D] [Linear k D] {G : Type w} [CommGroup G] (P : GroupFamily k D G)

/-- If the chosen isomorphisms of a group family are strictly associative, its associativity
scalars are all one. -/
theorem ω_eq_one_of_assoc
    (hassoc : ∀ g h l : G, (P.mulIso g h).hom ▷ P.obj l ≫ (P.mulIso (g * h) l).hom =
      (α_ (P.obj g) (P.obj h) (P.obj l)).hom ≫ P.obj g ◁ (P.mulIso h l).hom ≫
        (P.mulIso g (h * l)).hom ≫ P.eqHom (g * (h * l)) (g * h * l)) (g h l : G) :
    P.ω g h l = 1 := by
  have h1 := P.associator_comp_mulIso g h l
  have h3 : (α_ (P.obj g) (P.obj h) (P.obj l)).hom ≫ P.obj g ◁ (P.mulIso h l).hom ≫
      (P.mulIso g (h * l)).hom =
      ((P.mulIso g h).hom ▷ P.obj l ≫ (P.mulIso (g * h) l).hom) ≫
        P.eqHom (g * h * l) (g * (h * l)) := by
    rw [hassoc g h l]
    simp only [Category.assoc]
    rw [P.eqHom_comp_of_eq (mul_assoc g h l).symm, P.eqHom_self, Category.comp_id]
  rw [h3] at h1
  have h4 : (1 : k) • (P.eqIso (mul_assoc g h l)).hom =
      (P.ω g h l : k) • (P.eqIso (mul_assoc g h l)).hom := by
    rw [one_smul, P.eqIso_hom,
      ← cancel_epi ((P.mulIso g h).hom ▷ P.obj l ≫ (P.mulIso (g * h) l).hom), h1,
      Linear.comp_smul]
    simp only [Category.assoc]
  exact Units.ext (P.smul_iso_injective _ h4).symm

variable [MonoidalPreadditive D] [HasFiniteBiproducts D] [BraidedCategory D]

end GroupFamily

end PointedCenter

namespace CatLib.TensorCategory

open PointedCenter

universe w v u

/-- A monoidal, linear equivalence from graded vector spaces to a braided category that
intertwines the braiding with the exchange of factors multiplied by the braiding scalars of an
abelian 3-cocycle is a braided equivalence, once the associator of the graded vector spaces is
the 3-cocycle of the abelian 3-cocycle. -/
theorem isBraidedEquivalent_vecG_of_cocycle_eq {k : Type w} [Field k] {G : Type} [CommGroup G]
    (ζ : AbelianThreeCocycle.cocycles G kˣ) {ω : associatorCocycles G kˣ}
    (hω : AbelianThreeCocycle.associator ζ = ω)
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] (F : VecG k ω ⥤ C) [F.Monoidal] [F.Additive] [F.Linear k]
    [F.IsEquivalence]
    (hF : ∀ X Y : VecG k ω, Functor.LaxMonoidal.μ F X Y ≫
        F.map (VecG.braidingIso ζ.1.2 X Y).hom =
      (β_ (F.obj X) (F.obj Y)).hom ≫ Functor.LaxMonoidal.μ F Y X) :
    IsBraidedEquivalent k (VecG k (AbelianThreeCocycle.associator ζ)) C := by
  subst hω
  let hB : F.Braided := { braided := hF }
  exact ⟨F, hB, IsFaithfulExactLinear.of_isEquivalence F, inferInstance⟩

/-- **A pointed braided fusion category with a strict system of representatives is a category
of graded vector spaces.** Let `x g`, for `g` in an abelian group, be simple objects of a
braided fusion category, pairwise non-isomorphic, with only scalar endomorphisms, and
representing every simple object; let `e : 𝟙 ≅ x 1` be an isomorphism and let
`m g h : x g ⊗ x h ≅ x (g * h)` be strictly associative isomorphisms on which the braiding acts
by the scalars `c g h` of an abelian 3-cocycle `(1, c)`. Then the category is braided equivalent
to the graded vector spaces with the braiding given by `c`. No unit law is assumed: the unit
constraint of the equivalence is a scalar multiple of `e`. -/
theorem isBraidedEquivalent_vecG_of_pointedSystem
    {k : Type w} [Field k] {G : Type} [CommGroup G]
    (ζ : AbelianThreeCocycle.cocycles G kˣ) (hζ : ∀ g h l : G, ζ.1.1 g h l = 1)
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [AdmitsFusion k C]
    (x : G → C) (hx : ∀ g, Simple (x g))
    (hend : ∀ g (f : x g ⟶ x g), ∃ a : k, f = a • 𝟙 (x g))
    (hsimple : ∀ X : C, Simple X → ∃ g : G, Nonempty (X ≅ x g))
    (hne : ∀ g h : G, Nonempty (x g ≅ x h) → g = h)
    (e : 𝟙_ C ≅ x 1)
    (m : ∀ g h : G, x g ⊗ x h ≅ x (g * h))
    (hassoc : ∀ g h l : G,
      (m g h).hom ▷ x l ≫ (m (g * h) l).hom =
        (α_ (x g) (x h) (x l)).hom ≫ x g ◁ (m h l).hom ≫ (m g (h * l)).hom ≫
          eqToHom (by rw [mul_assoc]))
    (hbraid : ∀ g h : G, (β_ (x g) (x h)).hom ≫ (m h g).hom =
      ((ζ.1.2 g h : kˣ) : k) • ((m g h).hom ≫ eqToHom (by rw [mul_comm]))) :
    IsBraidedEquivalent k (VecG k (AbelianThreeCocycle.associator ζ)) C := by
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  have := AdmitsLocallyFinite.hasFiniteBiproducts k C
  have := AdmitsLocallyFinite.hasKernels k C
  let P : GroupFamily k C G :=
    { obj := x
      mulIso := m
      unitIso := e
      exists_smul := hend
      id_ne_zero := fun g => haveI := hx g; id_nonzero (x g) }
  have hone : ∀ g h l : G, P.ω g h l = 1 := P.ω_eq_one_of_assoc fun g h l => by
    rw [P.eqHom_of_eq (mul_assoc g h l).symm]
    exact hassoc g h l
  have hcoc : AbelianThreeCocycle.associator ζ = P.cocycle :=
    Subtype.ext (funext fun g => funext fun h => funext fun l => (hζ g h l).trans (hone g h l).symm)
  have hzero : ∀ a b : G, a ≠ b → ∀ f : P.obj a ⟶ P.obj b, f = 0 := by
    intro a b hab f
    by_contra hf
    have := hx a
    have := hx b
    have : IsIso f := isIso_of_hom_simple hf
    exact hab (hne a b ⟨asIso f⟩)
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  have hsum : ∀ Y : C, ∃ (n : ℕ) (a : Fin n → G), Nonempty (P.sumObj a ≅ Y) := by
    intro Y
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨i⟩⟩ := CatLib.HasSimpleBiproducts.decompose Y
    choose a ha using fun j => hsimple (S j) (hS j)
    exact ⟨n, a, ⟨biproduct.mapIso (fun j => (ha j).some.symm) ≪≫
      (biproduct.uniqueUpToIso S hb).symm ≪≫ i.symm⟩⟩
  have := P.vecFunctor_isEquivalence hzero hsum
  refine isBraidedEquivalent_vecG_of_cocycle_eq ζ hcoc P.vecFunctor fun X Y => ?_
  exact P.tensorator_comp_matHom_braiding ζ.1.2 (fun g h => by
    rw [P.eqHom_of_eq (mul_comm g h)]
    exact hbraid g h) X.deg Y.deg

end CatLib.TensorCategory
