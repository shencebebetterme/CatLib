/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.Centralizer.Properties
public import CatLib.TensorCategory.ComplexLine
public import CatLib.TensorCategory.FDRep
public import CatLib.TensorCategory.TensorInverseVec
public import CatLib.TensorCategory.Functor.Equivalence
public import CatLib.TensorCategory.SVec
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
open CatLib
/-! # Super vector spaces: the fermion and the symmetric fusion structure -/

noncomputable section

universe u

namespace CatLib.TensorCategory

namespace SVec

open CategoryTheory MonoidalCategory
open scoped TensorProduct

/-- Super vector spaces form a fusion category over `ℂ`. -/
instance isFusion : AdmitsFusion ℂ SVec.1 :=
  fdRep_isFusion ℂ (Multiplicative (ZMod 2))

/-- The braiding of two super vector spaces, as a morphism, is the exchange of factors after
the sign operator of the two parity involutions. -/
theorem braiding_hom (X Y : SVec.1) :
    (β_ X Y).hom = signTwist ℂ (parity X) (parity Y) ≫ (swap X Y).hom :=
  rfl

/-- The category of super vector spaces is symmetric, so all of its objects are
transparent. -/
theorem mugerCenter_eq_top : mugerCenter SVec.1 = ⊤ :=
  (mugerCenter_eq_top_iff SVec.1).2 braiding_symmetry

/-- An element `g` of `ℤ/2` acts on the fermion by the scalar `(-1)^g`. -/
theorem fermion_ρ (g : Multiplicative (ZMod 2)) :
    (fermion.ρ g).asHom = ((-1 : ℂ) ^ (Multiplicative.toAdd g).val) • 𝟙 (FGModuleCat.of ℂ ℂ) := by
  change ((algebraMap ℂ (End (FGModuleCat.of ℂ ℂ))) ((-1 : ℂ) ^ (Multiplicative.toAdd g).val)).asHom = _
  rw [Algebra.algebraMap_eq_smul_one]
  rfl

/-- The parity involution of the fermion is `-1`. -/
theorem parity_fermion : parity fermion = -𝟙 fermion := by
  apply Action.Hom.ext
  change (fermion.ρ (Multiplicative.ofAdd 1)).asHom = -𝟙 (FGModuleCat.of ℂ ℂ)
  rw [fermion_ρ, toAdd_ofAdd, ZMod.val_one, pow_one, neg_one_smul]

/-- The parity involution of the unit object is the identity. -/
theorem parity_unit : parity (𝟙_ SVec.1) = 𝟙 (𝟙_ SVec.1) :=
  Action.Hom.ext rfl

/-- The plain exchange of the two factors of the tensor square of the fermion is the
identity. -/
theorem swap_fermion_fermion : (swap fermion fermion).hom = 𝟙 (fermion ⊗ fermion) :=
  Action.Hom.ext braiding_line_line

/-- The braiding of the fermion with itself is `-1`. -/
theorem braiding_fermion_fermion : (β_ fermion fermion).hom = -𝟙 (fermion ⊗ fermion) := by
  rw [braiding_hom, parity_fermion, signTwist_neg_id_neg_id, swap_fermion_fermion,
    Category.comp_id]

/-- The fermion is not a zero object: its identity is not zero. -/
theorem id_fermion_ne_zero : 𝟙 fermion ≠ 0 := by
  intro h
  have h1 : (LinearMap.id : ℂ →ₗ[ℂ] ℂ) 1 = (0 : ℂ →ₗ[ℂ] ℂ) 1 :=
    congrArg (fun f : fermion ⟶ fermion => (show ℂ →ₗ[ℂ] ℂ from f.hom.hom.hom) (1 : ℂ)) h
  exact one_ne_zero h1

/-- The fermion is not isomorphic to the unit object: an isomorphism would intertwine the
parity involutions `-1` and `1`. -/
theorem not_nonempty_fermion_iso_unit : ¬ Nonempty (fermion ≅ 𝟙_ SVec.1) := by
  rintro ⟨e⟩
  have h := parity_naturality e.hom
  rw [parity_fermion, parity_unit, Category.comp_id, Preadditive.neg_comp, Category.id_comp] at h
  have h0 : e.hom = 0 := by
    have h2 : (2 : ℂ) • e.hom = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  apply id_fermion_ne_zero
  rw [← e.hom_inv_id, h0, Limits.zero_comp]

/-- The tensor square of the fermion is isomorphic to the unit object. -/
theorem nonempty_fermion_tensor_fermion_iso_unit : Nonempty (fermion ⊗ fermion ≅ 𝟙_ SVec.1) := by
  refine ⟨Action.mkIso (λ_ (𝟙_ (FGModuleCat ℂ))) ?_⟩
  intro g
  have hc : ((-1 : ℂ) ^ (Multiplicative.toAdd g).val) *
      ((-1 : ℂ) ^ (Multiplicative.toAdd g).val) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  have h := smul_id_tensorHom_comp_leftUnitor _ hc
  rw [← fermion_ρ g] at h
  exact h

/-- The fermion is a simple object. -/
instance simple_fermion : Simple fermion :=
  fdRep_simple_of_finrank_eq_one (k := ℂ) (G := Multiplicative (ZMod 2)) (V := fermion)
    (Module.finrank_self ℂ)

/-- Super vector spaces form an abelian category. -/
instance : Abelian SVec.1 :=
  inferInstanceAs (Abelian (Action (FGModuleCat ℂ) (Multiplicative (ZMod 2))))

/-- The two elements of `ℤ/2`. -/
theorem eq_one_or_eq_ofAdd_one :
    ∀ g : Multiplicative (ZMod 2), g = 1 ∨ g = Multiplicative.ofAdd 1 := by
  decide

/-- The unit object is simple. -/
instance simple_unit : Simple (𝟙_ SVec.1) :=
  fdRep_simple_of_finrank_eq_one (k := ℂ) (G := Multiplicative (ZMod 2)) (V := 𝟙_ SVec.1)
    (Module.finrank_self ℂ)

/-- An even vector `v` of a super vector space `X` is the image of `1` under a morphism from
the unit object. -/
theorem exists_hom_unit (X : SVec.1) (v : X.V)
    (hv : (parity X).hom.hom.hom v = v) : ∃ f : 𝟙_ SVec.1 ⟶ X, f.hom.hom.hom (1 : ℂ) = v := by
  refine ⟨⟨FGModuleCat.ofHom (LinearMap.toSpanSingleton ℂ X.V v), ?_⟩, ?_⟩
  · intro g
    apply FGModuleCat.hom_ext
    apply LinearMap.ext_ring
    rcases eq_one_or_eq_ofAdd_one g with rfl | rfl
    · change (1 : ℂ) • v = (X.ρ 1).asHom.hom.hom ((1 : ℂ) • v)
      rw [map_one]
      rfl
    · change (1 : ℂ) • v = (parity X).hom.hom.hom ((1 : ℂ) • v)
      rw [one_smul, hv]
  · exact one_smul ℂ v

/-- An odd vector `v` of a super vector space `X` is the image of `1` under a morphism from
the fermion. -/
theorem exists_hom_fermion (X : SVec.1) (v : X.V)
    (hv : (parity X).hom.hom.hom v = -v) : ∃ f : fermion ⟶ X, f.hom.hom.hom (1 : ℂ) = v := by
  refine ⟨⟨FGModuleCat.ofHom (LinearMap.toSpanSingleton ℂ X.V v), ?_⟩, ?_⟩
  · intro g
    apply FGModuleCat.hom_ext
    apply LinearMap.ext_ring
    rcases eq_one_or_eq_ofAdd_one g with rfl | rfl
    · change (show ℂ from (fermion.ρ 1).asHom.hom.hom (1 : ℂ)) • v = (X.ρ 1).asHom.hom.hom ((1 : ℂ) • v)
      rw [map_one, map_one]
      rfl
    · change (show ℂ from (parity fermion).hom.hom.hom (1 : ℂ)) • v =
        (parity X).hom.hom.hom ((1 : ℂ) • v)
      rw [one_smul, hv, parity_fermion]
      change (-(1 : ℂ)) • v = -v
      rw [neg_smul, one_smul]
  · exact one_smul ℂ v

/-- Every simple super vector space is isomorphic to the unit object or to the fermion. -/
theorem nonempty_iso_unit_or_fermion_of_simple (X : SVec.1) [Simple X] :
    Nonempty (X ≅ 𝟙_ SVec.1) ∨ Nonempty (X ≅ fermion) := by
  have : FiniteDimensional ℂ (X ⟶ X) := AdmitsLocallyFinite.finite_hom X X
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ (parity X)
  have hid : 𝟙 X ≠ 0 := id_nonzero X
  have hcc : c * c = 1 := by
    have h := parity_comp_parity X
    rw [← hc, Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul] at h
    by_contra hne
    apply hid
    have h2 : (c * c - 1) • 𝟙 X = 0 := by rw [sub_smul, h, one_smul, sub_self]
    exact (smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hne)
  obtain ⟨v, hv⟩ : ∃ v : X.V, v ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    apply hid
    apply Action.Hom.ext
    apply FGModuleCat.hom_ext
    ext v
    rw [hall v]
    exact (hall _)
  have hpar : (parity X).hom.hom.hom v = c • v := by
    rw [← hc]
    rfl
  rcases mul_self_eq_one_iff.1 hcc with rfl | rfl
  · obtain ⟨f, hf⟩ := exists_hom_unit X v (by rw [hpar, one_smul])
    have hf0 : f ≠ 0 := fun h0 => hv (by rw [← hf, h0]; rfl)
    have := isIso_of_hom_simple hf0
    exact Or.inl ⟨(asIso f).symm⟩
  · obtain ⟨f, hf⟩ := exists_hom_fermion X v (by rw [hpar, neg_smul, one_smul])
    have hf0 : f ≠ 0 := fun h0 => hv (by rw [← hf, h0]; rfl)
    have := isIso_of_hom_simple hf0
    exact Or.inr ⟨(asIso f).symm⟩

end SVec

end CatLib.TensorCategory
