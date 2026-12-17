/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:20:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ColumnBaseChange
public import CatLib.FusionCategory.Frobenius.InvariantFiniteness
public import Mathlib.Algebra.Module.FinitePresentation

/-! # Clearing local freeness simultaneously on all simple columns

Finite presentation lets the inverse of each localized degree-one
map descend up to a denominator. There are finitely many simple
isomorphism classes, so one denominator works for the entire ind-object.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

theorem scaled_section_of_localized_bijective {R M N : Type*} [CommRing R]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    [Module.FinitePresentation R N] (S : Submonoid R) (f : M →ₗ[R] N)
    (h : Function.Bijective (LocalizedModule.map S f)) :
    ∃ (s : S) (v : N →ₗ[R] M), ∀ x, f (v x) = s.val • x := by
  let i := LocalizedModule.mkLinearMap S M
  let j := LocalizedModule.mkLinearMap S N
  let e := LinearEquiv.ofBijective (IsLocalizedModule.map S i j f) h
  obtain ⟨g,s,hg⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule S i
    (e.symm.toLinearMap.comp j)
  have he : j.comp (f.comp g) = j.comp (s.val • LinearMap.id) := by
    ext x
    have t : i (g x) = s.val • e.symm (j x) := LinearMap.congr_fun hg x
    change j (f (g x)) = j (s.val • x)
    rw [← IsLocalizedModule.map_apply S i j f, t, map_smul, map_smul]
    exact congrArg (s.val • ·) (e.apply_symm_apply (j x))
  obtain ⟨t,ht⟩ := Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule S j _ _ he
  refine ⟨t*s,t.val • g,fun x => ?_⟩
  rw [LinearMap.smul_apply, map_smul, Submonoid.coe_mul, mul_smul]
  exact LinearMap.congr_fun ht x

namespace BraidCoinvariants.BaseColumns
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (X : C)
local notation "R" => InvariantAlgebra X

theorem localized_degreeOne (S : Submonoid R) (h : GeneratedFreely X (Localization S)) (U : C) :
    Function.Bijective (LocalizedModule.map S (degreeOne X U)) := by
  let e := LocalizedModule.equivTensorProduct S (R ⊗[ℂ] (U ⟶ X))
  let d := LocalizedModule.equivTensorProduct S (ColumnModule X U)
  refine (d.bijective.of_comp_iff' _).mp ?_
  have eq : (degreeOne X U).baseChange (Localization S) ∘ e =
      d ∘ LocalizedModule.map S (degreeOne X U) := by
    funext x
    induction x with | _ y s
    simp only [Function.comp_apply, e, d, LocalizedModule.equivTensorProduct_apply_mk,
      LocalizedModule.map_mk, LinearMap.baseChange_tmul]
  rw [← eq]
  exact (h U).comp e.bijective

theorem simple_sections (S : Submonoid R) (h : GeneratedFreely X (Localization S)) :
    ∃ s : S, ∀ i : SimpleClass C,
      ∃ v : ColumnModule X i.rep →ₗ[R] R ⊗[ℂ] (i.rep ⟶ X),
        ∀ x, degreeOne X i.rep (v x) = s.val • x := by
  let := finiteType_invariants_complex X
  let := Algebra.FiniteType.isNoetherianRing ℂ R
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass C)
  have one (i : SimpleClass C) :
      ∃ (s : S) (v : ColumnModule X i.rep →ₗ[R] R ⊗[ℂ] (i.rep ⟶ X)),
        ∀ x, degreeOne X i.rep (v x) = s.val • x := by
    let := finite_columns_complex X i.rep
    let := Module.finitePresentation_of_finite R (ColumnModule X i.rep)
    exact scaled_section_of_localized_bijective S _ (localized_degreeOne X S h i.rep)
  choose s v hv using one
  refine ⟨∏ i, s i,fun i => ?_⟩
  let t := ∏ j ∈ Finset.univ.erase i, s j
  refine ⟨t.val • v i,fun x => ?_⟩
  rw [LinearMap.smul_apply, map_smul, hv, ← mul_smul,
    ← Finset.prod_erase_mul _ s (Finset.mem_univ i)]
  rfl

end BraidCoinvariants.BaseColumns
end CatLib.Frobenius
