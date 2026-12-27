/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Semisimple.Projective
/-
Symmetric fusion categories are categories of representations of finite supergroups.
-/
public import CatLib.TwoCategory.EmergentFermions.Deligne.FibreRepresentation
public import CatLib.TwoCategory.EmergentFermions.Deligne.FusionFibre
public import CatLib.TwoCategory.FusionTwo.TransparentTannakian
public import CatLib.TensorCategory.Tannaka.DeligneClassification

@[expose] public section
open CatLib
/-!
# Deligne's theorem for symmetric fusion categories

Over an algebraically closed field of characteristic zero every symmetric fusion category is, as
a braided category, the category of representations of a finite group `G` with the exchange of
tensor factors signed by a central element of square one.

* `CatLib.HigherCategory.EmergentFermions.isSupergroupRep_of_symmetric`: the theorem.
-/

open CategoryTheory MonoidalCategory CatLib.TensorCategory Limits CategoryTheory.Semisimple
open CategoryTheory.FibreFunctor

universe v u

namespace CatLib.HigherCategory.EmergentFermions

section Untwist

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- In a category with a braided fibre functor, the braiding corrected by the signs of an
involution of the identity functor is the signed exchange of the factors of representations. -/
theorem exists_equivalence_signTwist (F : C ⥤ ModuleCat.{v} k) [F.Braided] [F.Additive]
    [F.Linear k] [F.Faithful] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [∀ X, Module.Finite k (F.obj X)] [Module.Finite k (CoendCoalgebra F)] (θ : 𝟭 C ⟶ 𝟭 C)
    [NatTrans.IsMonoidal θ] (hθ : θ ≫ θ = 𝟙 (𝟭 C)) :
    ∃ (G : Type v) (_ : Group G) (_ : Finite G) (u : G) (hu : u ∈ Subgroup.center G),
      u ^ 2 = 1 ∧ ∃ (e : C ≌ FDRep k G) (_ : e.functor.Monoidal), e.functor.Linear k ∧
        ∀ X Y : C, Functor.LaxMonoidal.μ e.functor X Y ≫
            e.functor.map (signTwist k (θ.app X) (θ.app Y) ≫ (β_ X Y).hom) =
          FDRep.superBraiding u hu (e.functor.obj X) (e.functor.obj Y) ≫
            Functor.LaxMonoidal.μ e.functor Y X := by
  obtain ⟨G, _, _, u, hu, Φ, _, hu2, _, _, hΦ⟩ := exists_braided_equivalence F θ hθ
  refine ⟨G, inferInstance, inferInstance, u, hu, hu2, Φ.asEquivalence,
    inferInstanceAs Φ.Monoidal, inferInstanceAs (Φ.Linear k), fun X Y => ?_⟩
  have : Φ.Additive := Functor.additive_of_preserves_binary_products Φ
  change Functor.LaxMonoidal.μ Φ X Y ≫ Φ.map _ =
    FDRep.superBraiding u hu (Φ.obj X) (Φ.obj Y) ≫ Functor.LaxMonoidal.μ Φ Y X
  rw [Φ.map_comp, ← Category.assoc, μ_comp_map_signTwist, hΦ, hΦ, Category.assoc,
    Functor.LaxBraided.braided, FDRep.superBraiding_eq_signTwist, Category.assoc]

end Untwist

variable (k : Type v) [Field k] [IsAlgClosed k] [CharZero k] {E : Type u} [Category.{v} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [AdmitsFusion k E]

/-- **Deligne's theorem for symmetric fusion categories.** -/
theorem isSupergroupRep_of_symmetric (hsym : ∀ X Y : E, Centralizes X Y) :
    CatLib.TwoCategory.IsSupergroupRep k E := by
  obtain ⟨ab, rfl⟩ := AdmitsLocallyFinite.abelian (k := k) (C := E)
  let := AdmitsMultitensor.monoidalPreadditive (k := k) (C := E)
  let := AdmitsMultitensor.rigidCategory k E
  have : IsFusionCategory k E := @AdmitsFusion.laws k _ E _ _ _ _ inferInstance inferInstance
  let := FusionCategory.ofExisting k E
  let : SymmetricCategory E := { symmetry := hsym }
  obtain ⟨G, g, fin, u, hu, sq, ⟨e⟩⟩ := exists_super_rep_equivalence_over k E
  let : BraidedCategory (FDRep k G) := (Tannaka.representationSymmetry k u hu sq).toBraidedCategory
  exact ⟨G, g, fin, u, Subgroup.mem_center_iff.mpr hu, (pow_two u).trans sq, e.equiv,
    e.braided.toMonoidal, e.linear, fun X Y => Functor.LaxBraided.braided (F := e.equiv.functor) X Y⟩

end CatLib.HigherCategory.EmergentFermions
