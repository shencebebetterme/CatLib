/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:05:39 +08:00
-/
import integrations.gln.CurveComparison
import AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.FrobeniusLift
import AnabelianGeometry.Foundations.FundamentalGroups.DrinfeldLemma.ConjugatePoints
import AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.FrobeniusOnConstants

/-! # The arithmetic and geometric Frobenius conventions on a curve

The field of constants fixed by the absolute Galois group is the given
finite field. For two lifts of the same power on the constants, their
images differ by an element of the geometric group.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory
open Module Polynomial

namespace AffineCurve

variable {A M : Type} [Group A] [TopologicalSpace A] [Group M] [TopologicalSpace M]
  {p : ℕ} [Fact p.Prime] {i : M →* A} {C : AffineCurve i p}

theorem Constants.size (F : C.Constants) : Nat.card C.k = p ^ F.r := by
  have : CharP C.K p := charP_of_injective_algebraMap (algebraMap C.k C.K).injective p
  let := Fintype.ofFinite C.k
  let Q := {x // x ∈ kSet (K := C.K) p ∧ ∀ g ∈ (⊤ : Subgroup (GK C.K)), g x = x}
  let a := (algebraMap C.K (Cl C.K)).comp (algebraMap C.k C.K)
  have e (y : C.k) : a y ∈ kSet (K := C.K) p := by
    obtain ⟨f,_,h⟩ := FiniteField.card C.k p
    exact ⟨f,f.pos,by rw [← h,← map_pow,FiniteField.pow_card]⟩
  let u : C.k → Q := fun y => ⟨a y,e y,fun g _ => g.commutes _⟩
  have sur : Function.Surjective u := by
    rintro ⟨x,hx,h⟩
    obtain ⟨v,rfl⟩ := LocalSystemEquidistribution.RigA.mem_range_algebraMap_of_isSeparable_of_fixed
      x (mem_separableClosure_iff.mp (isSeparable_of_mem_kSet hx))
      (fun g => h g (Subgroup.mem_top g))
    obtain ⟨n,hn,pw⟩ := hx
    have ev : v ^ p ^ n = v := (algebraMap C.K (Cl C.K)).injective (by rw [map_pow]; exact pw)
    have alg : IsAlgebraic C.k v := by
      refine ⟨X ^ p ^ n - X,sub_ne_zero.mpr ?_,by simp [ev]⟩
      have gt := Nat.one_lt_pow (show n ≠ 0 by omega) (Fact.out : p.Prime).one_lt
      intro eq
      have k := congrArg natDegree eq
      rw [natDegree_X_pow,natDegree_X] at k
      exact gt.ne' k
    obtain ⟨y,rfl⟩ := C.global.2.2 v alg
    exact ⟨y,rfl⟩
  rw [← F.card]
  exact Nat.card_congr (Equiv.ofBijective u
    ⟨fun _ _ h => a.injective (congrArg Subtype.val h),sur⟩)

omit [Fact p.Prime] in
theorem Constants.diff (F : C.Constants) (g : GK C.K) (n : ℕ)
    (h : ∀ x ∈ kSet (K := C.K) p, g x = x ^ p ^ (F.r*n)) :
    ∃ y, C.map g = C.map F.lift ^ n * i y := by
  have u : (F.lift ^ n)⁻¹ * g ∈ GeometricGaloisSubgroup₇ p (⊤ : Subgroup (GK C.K)) := by
    refine ⟨Subgroup.mem_top _,?_⟩
    rintro ⟨x,hx⟩
    change (F.lift ^ n)⁻¹ (g x) = x
    rw [h x hx,← F.powers n x hx]
    exact (F.lift ^ n).symm_apply_apply x
  refine ⟨C.geom ⟨_,u⟩,?_⟩
  rw [C.lift,← map_pow,← map_mul]
  exact congrArg C.map (mul_inv_cancel_left (F.lift ^ n) g).symm

end AffineCurve
end CatLib.Frobenius.Gln
