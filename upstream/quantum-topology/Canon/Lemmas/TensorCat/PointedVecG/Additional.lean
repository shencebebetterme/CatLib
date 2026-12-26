/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from Canon.Lemmas.TensorCat.PointedVecG.
-/
module
/-
Pointed fusion categories are categories of graded vector spaces with twisted associator.
-/
public import Canon.Lemmas.PointedCenter.OfPointed
public import Canon.Lemmas.TensorCat.AssociatorTwist.Additional
public import Canon.Lemmas.TensorCat.Functor.Additional
public import Canon.Lemmas.TensorCat.PointedVecG
public import Canon.TensorCat.VecG.Additional

@[expose] public section
/-! # Pointed fusion categories are categories of graded vector spaces -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory PointedCenter

universe w v u

/-- **Pointed fusion categories are categories of graded vector spaces.** A pointed fusion
category over an algebraically closed field is tensor equivalent to the category `Vec_G^ω` of
finite-dimensional `G`-graded vector spaces with associator twisted by a 3-cocycle `ω`, for a
finite group `G`: the group of isomorphism classes of its simple objects. -/
theorem exists_isTensorEquivalent_vecG_of_isPointed {k : Type w} [Field k] [IsAlgClosed k]
    {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [IsFusion k D] (hD : IsPointed D) :
    ∃ (G : Type u) (_ : Group G) (_ : Finite G) (ω : groupCohomology.mulCocycles₃ G kˣ),
      IsTensorEquivalent k (VecG k ω) D := by
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := D)
  have : HasFiniteBiproducts D := Abelian.hasFiniteBiproducts
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  have hend := IsTensor.unit_end (k := k) (C := D)
  have hunit : ∀ f : 𝟙_ D ⟶ 𝟙_ D, ∃ c : k, f = c • 𝟙 (𝟙_ D) := fun f => by
    obtain ⟨c, hc⟩ := exists_smul_id_eq hend f
    exact ⟨c, hc.symm⟩
  have h1 : 𝟙 (𝟙_ D) ≠ 0 := id_ne_zero_of_bijective_algebraMap hend
  let P : GroupFamily k D (Skeleton D)ˣ := unitsFamily k D hunit h1
  -- the members of the family are simple objects
  have hs : ∀ a : (Skeleton D)ˣ, Simple (unitObj a) := fun a => by
    refine simple_of_finrank_end_eq_one k (unitObj a) ?_
    rw [finrank_eq_one_iff_of_nonzero' (𝟙 (unitObj a)) (P.id_ne_zero a)]
    intro f
    obtain ⟨c, hc⟩ := P.exists_smul a f
    exact ⟨c, hc.symm⟩
  -- hence the group is finite
  have hfin : Finite (Skeleton D)ˣ := by
    have := SimpleClass.finite_of_isFiniteAbelian k D
    refine Finite.of_injective
      (fun a : (Skeleton D)ˣ => @SimpleClass.mk D _ _ (unitObj a) (hs a)) ?_
    intro a b hab
    have := hs a
    have := hs b
    obtain ⟨e⟩ := (SimpleClass.mk_eq_mk_iff (unitObj a) (unitObj b)).mp hab
    exact unit_ext e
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
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k Y
    have hinv : ∀ i, ∃ Z : D, Nonempty (S i ⊗ Z ≅ 𝟙_ D) ∧ Nonempty (Z ⊗ S i ≅ 𝟙_ D) := fun i =>
      exists_tensor_iso_unit_of_isInvertible (hD (S i) (hS i))
    choose Z hZ hZ' using hinv
    exact ⟨n, fun i => unitOfIso (hZ i).some (hZ' i).some,
      ⟨biproduct.mapIso (fun i => unitObjIso (hZ i).some (hZ' i).some) ≪≫
        (biproduct.uniqueUpToIso S hb).symm ≪≫ e.symm⟩⟩
  have := P.vecFunctor_isEquivalence hzero hsum
  exact ⟨(Skeleton D)ˣ, inferInstance, hfin, P.cocycle, P.vecFunctor, inferInstance,
    IsTensorFunctor.of_isEquivalence P.vecFunctor, inferInstance⟩

end TensorCat
