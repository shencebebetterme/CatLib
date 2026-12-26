/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.PointedVecG.
-/
module
/-
Pointed fusion categories are categories of graded vector spaces with twisted associator.
-/
public import CatLib.FusionCategory.Pointed.Center.OfPointed
public import CatLib.TensorCategory.AssociatorTwist.Properties
public import CatLib.TensorCategory.Functor.Equivalence.Properties
public import CatLib.TensorCategory.PointedVecG
public import CatLib.Models.GradedVec.Scalar.Properties

@[expose] public section
open CatLib
/-! # Pointed fusion categories are categories of graded vector spaces -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory PointedCenter

universe w v u

/-- **Pointed fusion categories are categories of graded vector spaces.** A pointed fusion
category over an algebraically closed field is tensor equivalent to the category `Vec_G^ω` of
finite-dimensional `G`-graded vector spaces with associator twisted by a 3-cocycle `ω`, for a
finite group `G`: the group of isomorphism classes of its simple objects. -/
theorem exists_isTensorEquivalent_vecG_of_isPointed {k : Type w} [Field k] [IsAlgClosed k]
    {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [AdmitsFusion k D] (hD : CatLib.IsPointedTensorCategory (C := D)) :
    ∃ (G : Type u) (_ : Group G) (_ : Finite G) (ω : groupCohomology.mulCocycles₃ G kˣ),
      IsTensorEquivalent k (VecG k ω) D := by
  obtain ⟨a, rfl⟩ := AdmitsLocallyFinite.abelian (k := k) (C := D)
  have : HasFiniteBiproducts D := Abelian.hasFiniteBiproducts
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := D)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := D)
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := D)
  have hend := AdmitsTensor.unit_scalars (k := k) (C := D)
  have hunit : ∀ f : 𝟙_ D ⟶ 𝟙_ D, ∃ c : k, f = c • 𝟙 (𝟙_ D) := fun f => by
    obtain ⟨c, hc⟩ := exists_smul_id_eq hend f
    exact ⟨c, hc.symm⟩
  have h1 : 𝟙 (𝟙_ D) ≠ 0 := id_ne_zero_of_bijective_algebraMap hend
  let P : GroupFamily k D (Skeleton D)ˣ := unitsFamily k D hunit h1
  have := AdmitsTensor.simple_unit k D
  have := AdmitsFiniteAbelian.finite_simples (k := k) (C := D)
  have hfin := Finite.of_equiv _ (simpleClassEquivTensorUnits hD)
  have hs : ∀ a : (Skeleton D)ˣ, Simple (unitObj a) := fun a =>
    (show IsTensorInvertible (unitObj a) from
      ⟨unitObj a⁻¹, ⟨unitObjMulInvIso a⟩, ⟨unitObjInvMulIso a⟩⟩).simple
  -- different members admit no non-zero morphism, by Schur's lemma
  have hzero : ∀ a b : (Skeleton D)ˣ, a ≠ b → ∀ f : unitObj a ⟶ unitObj b, f = 0 := by
    intro a b hab f
    by_contra hf
    have := hs a
    have := hs b
    have : IsIso f := isIso_of_hom_simple hf
    exact hab (unit_ext (asIso f))
  -- every object is a finite direct sum of simple, hence invertible, objects
  have hsum : ∀ Y : D, ∃ (n : ℕ) (a : Fin n → (Skeleton D)ˣ), Nonempty (P.sumObj a ≅ Y) := by
    intro Y
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := CatLib.HasSimpleBiproducts.decompose Y
    exact ⟨n, fun i => simpleClassEquivTensorUnits hD (SimpleClass.of (S i)),
      ⟨biproduct.mapIso (fun i => simpleUnitObjIso hD (S i)) ≪≫
        (biproduct.uniqueUpToIso S hb).symm ≪≫ e.symm⟩⟩
  have := P.vecFunctor_isEquivalence hzero hsum
  exact ⟨(Skeleton D)ˣ, inferInstance, hfin, P.cocycle, P.vecFunctor, inferInstance,
    IsFaithfulExactLinear.of_isEquivalence P.vecFunctor, inferInstance⟩

end CatLib.TensorCategory
