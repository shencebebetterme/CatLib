/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:48:19 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.HighestWeight.CharacterBasis

/-! # Exactness on weight spaces

At a parameter of infinite order a weight vector in a quotient lifts to
a weight vector of the same weight. Consequently formal characters are
additive on short exact sequences of finite-dimensional type-one modules.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup

variable {k I Λ V W T : Type*} [Field k] [AddCommGroup Λ] {D : Datum k I}
  {R : LatticeDatum D Λ}
  [AddCommGroup V] [Module k V] [Module R.AlgebraOf V] [IsScalarTower k R.AlgebraOf V]
  [AddCommGroup W] [Module k W] [Module R.AlgebraOf W] [IsScalarTower k R.AlgebraOf W]
  [AddCommGroup T] [Module k T] [Module R.AlgebraOf T] [IsScalarTower k R.AlgebraOf T]

/-- Restriction of an intertwiner to a weight space. -/
def weightMap (f : V →ₗ[R.AlgebraOf] W) (a : Λ →+ ℤ) :
    weightSpace R V a →ₗ[k] weightSpace R W a :=
  (f.restrictScalars k).restrict fun _ h => map_mem_weightSpace f h

theorem weightMap_injective {f : V →ₗ[R.AlgebraOf] W} (hf : Function.Injective f)
    (a : Λ →+ ℤ) : Function.Injective (weightMap f a) :=
  fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h))

theorem weightMap_surjective (hq : ¬ IsOfFinOrder D.q) (hV : IsTypeOne R V)
    {f : V →ₗ[R.AlgebraOf] W} (hf : Function.Surjective f)
    (a : Λ →+ ℤ) : Function.Surjective (weightMap f a) := by
  intro w
  let e := f.quotKerEquivOfSurjective hf
  have he := map_mem_weightSpace e.symm.toLinearMap w.property
  obtain ⟨v, hv, h⟩ := exists_mem_weightSpace_mk_eq (D.generic_powers hq)
    (S := {μ | ∀ i, (D.d i : ℤ) ∣ μ (R.root i)})
    ((isTypeOne_iff_iSup R V).mp hV) f.ker he
  refine ⟨⟨v, hv⟩, Subtype.ext ?_⟩
  exact (congrArg e h).trans (e.apply_symm_apply w.val)

theorem weightMap_exact {f : V →ₗ[R.AlgebraOf] W} {g : W →ₗ[R.AlgebraOf] T}
    (hf : Function.Injective f) (h : Function.Exact f g) (a : Λ →+ ℤ) :
    Function.Exact (weightMap f a) (weightMap g a) := by
  intro w
  constructor
  · intro hw
    obtain ⟨v, hv⟩ := (h w.val).mp (congrArg Subtype.val hw)
    have hv' : v ∈ weightSpace R V a := by
      intro μ
      apply hf
      rw [map_smul, LinearMap.map_smul_of_tower, hv]
      exact w.property μ
    exact ⟨⟨v, hv'⟩, Subtype.ext hv⟩
  · rintro ⟨v, rfl⟩
    exact Subtype.ext ((h (f v.val)).mpr ⟨_, rfl⟩)

/-- The middle term has the sum of the two outer characters. -/
theorem character_exact [FiniteDimensional k V] [FiniteDimensional k W] [FiniteDimensional k T]
    (hq : ¬ IsOfFinOrder D.q) (hW : IsTypeOne R W)
    {f : V →ₗ[R.AlgebraOf] W} {g : W →ₗ[R.AlgebraOf] T}
    (hf : Function.Injective f) (hg : Function.Surjective g) (h : Function.Exact f g) :
    character R W = character R V + character R T := by
  apply AddMonoidAlgebra.coeff_injective
  ext a
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_character (D.generic_powers hq)]
  have e := LinearMap.finrank_range_add_finrank_ker (weightMap g a)
  rw [LinearMap.range_eq_top.mpr (weightMap_surjective hq hW hg a), finrank_top,
    LinearMap.exact_iff.mp (weightMap_exact hf h a),
    LinearMap.finrank_range_of_inj (weightMap_injective hf a), add_comm] at e
  exact_mod_cast e.symm

end CatLib.QuantumGroup
