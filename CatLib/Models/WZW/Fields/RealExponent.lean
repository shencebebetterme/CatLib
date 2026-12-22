/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 16:38:51 +08:00
-/
module

public import CatLib.Models.WZW.Fields.CyclotomicDegree
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.FieldTheory.Finite.Basic

/-! # Prime conductor divisors force cyclic quotients of the real Galois group -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 200000

open SlTwo (realField)

def galExponent (K : IntermediateField ℚ ℂ) := Monoid.exponent Gal(K/ℚ)

theorem exponent_le {K : IntermediateField ℚ ℂ} (h : 0 < Module.finrank ℚ K) :
    galExponent K ≤ Module.finrank ℚ K := by
  let : FiniteDimensional ℚ K := FiniteDimensional.of_finrank_pos h
  exact (Nat.le_of_dvd (Fintype.card_pos (α := Gal(K/ℚ))) Group.exponent_dvd_card).trans
    AlgEquiv.card_le

variable {m q : ℕ}

theorem cyclotomic_extension (hm : 0 < m) :
    IsCyclotomicExtension {m} ℚ (cyclotomic m) := by
  let : NeZero m := ⟨hm.ne'⟩
  have p : IsPrimitiveRoot (zeta m) m := Complex.isPrimitiveRoot_exp _ hm.ne'
  exact (isCyclotomicExtension_singleton_iff_eq_adjoin m ℚ ℂ (cyclotomic m) p).mpr rfl

theorem real_abelian (hm : 0 < m) : IsAbelianGalois ℚ (realField m) := by
  let : IsCyclotomicExtension {m} ℚ (cyclotomic m) := cyclotomic_extension hm
  let : IsAbelianGalois ℚ (cyclotomic m) :=
    IsCyclotomicExtension.isAbelianGalois {m} ℚ (cyclotomic m)
  exact IsAbelianGalois.of_algHom (IntermediateField.inclusion (real_le_cyclotomic m))

theorem real_card (hm : 2 < m) : Nat.card Gal(realField m/ℚ) * 2 = m.totient := by
  let := real_abelian (by omega : 0 < m)
  have d := real_degree hm
  have pos := Nat.totient_pos.mpr (show 0 < m by omega)
  let : FiniteDimensional ℚ (realField m) := FiniteDimensional.of_finrank_pos (by omega)
  rwa [IsGalois.card_aut_eq_finrank]

theorem real_prime_cyclic (hq : q.Prime) : IsCyclic Gal(realField q/ℚ) := by
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  let := cyclotomic_extension hq.pos
  let := real_abelian hq.pos
  let : IsGalois ℚ (cyclotomic q) := IsCyclotomicExtension.isGalois {q} _ _
  let e := IsCyclotomicExtension.autEquivPow (cyclotomic q)
    (Polynomial.cyclotomic.irreducible_rat hq.pos)
  let : IsCyclic Gal(cyclotomic q/ℚ) := isCyclic_of_surjective _ e.symm.surjective
  let f := IntermediateField.inclusion (real_le_cyclotomic q)
  let := f.toRingHom.toAlgebra
  have := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  exact isCyclic_of_surjective _ (AlgEquiv.restrictNormalHom_surjective (cyclotomic q))

theorem real_mono (hm : 0 < m) (d : q ∣ m) : realField q ≤ realField m := by
  obtain ⟨a,e⟩ := d
  have f : cyclotomic q ≤ cyclotomic m := by
    rw [e,mul_comm]
    refine adjoin_simple_le_iff.mpr ?_
    rw [← zeta_multiple a q (by subst m; exact Nat.pos_of_mul_pos_left hm)]
    exact pow_mem (mem_adjoin_simple_self ℚ _) _
  let x := Real.cos (2*Real.pi/q)
  have a : (x : ℂ) ∈ realField q := mem_adjoin_simple_self ℚ _
  exact adjoin_simple_le_iff.mpr (real_mem hm (f (real_le_cyclotomic q a)) (Complex.conj_ofReal x))

private theorem cyclic_subfield {K L : Type*} [Field K] [Field L]
    [Algebra ℚ K] [Algebra ℚ L] [Normal ℚ K] [Normal ℚ L] [IsCyclic Gal(K/ℚ)]
    (f : K →ₐ[ℚ] L) :
    Nat.card Gal(K/ℚ) ∣ Monoid.exponent Gal(L/ℚ) := by
  let := f.toRingHom.toAlgebra
  have := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  rw [← IsCyclic.exponent_eq_card]
  exact MonoidHom.exponent_dvd (AlgEquiv.restrictNormalHom_surjective L)

theorem real_exponent_divisor (hm : 0 < m) (d : q ∣ m) (hq : q.Prime) (big : 2 < q) :
    q - 1 ∣ galExponent (realField m) * 2 := by
  let := real_abelian hm
  let := real_abelian hq.pos
  let := real_prime_cyclic hq
  have e := cyclic_subfield (IntermediateField.inclusion (real_mono hm d))
  rw [← Nat.totient_prime hq,← real_card big]
  exact Nat.mul_dvd_mul_right e 2

end CatLib.WZW
