/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:44:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CurveModels
public import Mathlib.Algebra.MvPolynomial.Funext

/-! # Curves through a prescribed point avoiding any finite list of denominators -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Axis

open MvPolynomial IsLocalRing

variable {k F E J : Type} [Field k] [Field F] [Field E] [Algebra k E] [Algebra F E]
    {V : ValuationSubring E} {t : E} {p m n : ℕ} {x : J → k} {v : J → E} {j : J}

theorem avoid [Infinite k] (x : J → k) {b : J → E} (nz : ∀ i, b i ≠ 0)
    {d : MvPolynomial J k} (nd : d ≠ 0) :
    ∃ c : J → k, (∀ i, c i ≠ 0) ∧
      aeval (fun i => algebraMap k E (x i) + algebraMap k E (c i) * b i) d ≠ 0 := by
  have : Infinite kˣ := by
    by_contra! h
    apply (Set.infinite_univ : (Set.univ : Set k).Infinite)
    refine ((Set.finite_range (fun a : kˣ => a.val)).insert 0).subset ?_
    intro a _
    by_cases e : a = 0
    · exact .inl e
    exact .inr ⟨Units.mk0 a e,rfl⟩
  let f (i : J) (a : kˣ) := algebraMap k E (x i) + algebraMap k E a.val * b i
  have inf (i : J) : (range (f i)).Infinite := by
    apply Set.infinite_range_of_injective
    intro u w h
    exact Units.ext ((algebraMap k E).injective (mul_right_cancel₀ (nz i) (add_left_cancel h)))
  have ex : ∃ y ∈ Set.pi univ (fun i => range (f i)), aeval y d ≠ 0 := by
    by_contra! h
    apply nd
    apply MvPolynomial.map_injective (algebraMap k E) (algebraMap k E).injective
    apply MvPolynomial.funext_set _ inf
    intro y hy
    rw [eval_map,map_zero,map_zero]
    exact h y hy
  obtain ⟨y,hy,e⟩ := ex
  choose c eq using fun i => (show ∃ a, f i a = y i from hy i (mem_univ _))
  refine ⟨fun i => (c i).val,fun i => (c i).ne_zero,?_⟩
  rwa [show (fun i => algebraMap k E (x i) + algebraMap k E (c i).val * b i) = y from
    funext eq]

def Center (x : J → k) (V : ValuationSubring E) (v : J → E) : Prop :=
  ∀ i, V.valuation (v i - algebraMap k E (x i)) < 1

theorem Center.evaluate (h : Center x V v) (c : ∀ a : k, algebraMap k E a ∈ V)
    (d : MvPolynomial J k) : aeval v d ∈ V ∧ (V.valuation (aeval v d) < 1 ↔ aeval x d = 0) := by
  let i : k →+* V := (algebraMap k E).codRestrict V.toSubring c
  let u : J → V := fun j => ⟨v j,by
    have m := (V.valuation_le_one_iff _).mp (h j).le
    simpa using V.toSubring.add_mem m (c (x j))⟩
  let e := eval₂Hom i u
  have eq : V.toSubring.subtype.comp e = (aeval v).toRingHom (R := k) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C]
      exact congrArg (fun x : V => x.val) (eval₂Hom_C i u a)
    intro j
    simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_X]
    exact congrArg (fun x : V => x.val) (eval₂Hom_X' i u j)
  have r : (residue V).comp e = ((residue V).comp i).comp (aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [e]
    intro j
    simp only [RingHom.comp_apply,e,eval₂Hom_X',AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom,aeval_X]
    rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff,V.valuation_lt_one_iff]
    exact h j
  have t : (e d).val = aeval v d := RingHom.congr_fun eq d
  refine ⟨t ▸ (e d).2,?_⟩
  rw [← t,← V.valuation_lt_one_iff,← residue_eq_zero_iff,
    show residue V (e d) = ((residue V).comp i) (aeval x d) from RingHom.congr_fun r d]
  exact map_eq_zero_iff _ ((residue V).comp i).injective

end Axis

end CatLib.Frobenius.External.Companion.Specialization
