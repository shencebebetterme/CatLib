/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 04:29:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrderedSubgroup
public import CatLib.FusionCategory.Frobenius.AffineOccurrences

/-! # Frobenius on the cover that orders the roots

The test classes in the ordering subgroup are exactly the classes
of ordered tuples. There is no change of degree. The statement
descends through any quotient retaining the permutation action.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.ColoredCoordinates
open CatLib.Frobenius.External.Companion.Affine Affine.NormalExtension MvPolynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {I : Type*} {n : ℕ} {w : Fin n → I} {k L : Type} [Field k] [Field L]
namespace RootFrame

variable {P : NormalExtension (Base w k)} (Y : RootFrame P)

theorem evaluate_ordered [Algebra k L] (w : Fin n → I) (z : Fin n → L) (f : Base w k) :
    aeval z (coefficientMap w k f) = aeval (encode w z) f := by
  suffices eq : (aeval z).toRingHom.comp (coefficientMap w k) =
      (aeval (R := k) (encode w z)).toRingHom from DFunLike.congr_fun eq f
  apply ringHom_ext
  · intro a
    rw [RingHom.comp_apply,coefficient_C]
    exact (aeval_C z a).trans (aeval_C (encode w z) a).symm
  intro i
  rw [RingHom.comp_apply,coefficient_X]
  let u := (aeval (R := k) z).toRingHom
  have h := encode_map w X u
  rw [show u ∘ X = z from funext (aeval_X _)] at h
  exact (congrFun h i).symm.trans (aeval_X _ _).symm

theorem distinct_ordered [Algebra k L] (w : Fin n → I) (z : Fin n → L) :
    aeval z (orderedDivisor w k) ≠ 0 ↔ Function.Injective z := by
  rw [orderedDivisor,evaluate_ordered,distinct]

variable [Finite k] {t : ℕ} [Fact t.Prime] [CharP k t] {d : ℕ+}

theorem has_ordered (w : Fin n → I) (hn : n ≤ Nat.card k) :
    ∃ d : ℕ+, Nonempty (Point (orderedDivisor w k) t d) := by
  let := Fintype.ofFinite k
  obtain ⟨z⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n) (β := k) (by simpa using hn)
  exact ⟨1,Affine.from_base z ((distinct_ordered w z).mpr z.injective) _⟩

theorem occurrence (g : Y.extension.G) :
    Y.extension.Occurs (orderedDivisor w k) t d g ↔ P.Occurs (divisor w k) t d (Y.forget g) := by
  have e : Y.ordered (orderedDivisor w k) = algebraMap (Base w k) P.S (divisor w k) :=
    DFunLike.congr_fun Y.over_base _
  constructor
  · rintro ⟨L,f,i,y,nz,b,a⟩
    exact ⟨L,f,i,y,fun h => nz ((congrArg y e).trans h),
      fun r => (congrArg y (Y.ordered_C r).symm).trans (b r),a⟩
  rintro ⟨L,f,i,y,nz,b,a⟩
  exact ⟨L,f,i,y,fun h => nz ((congrArg y e.symm).trans h),
    fun r => (congrArg y (Y.ordered_C r)).trans (b r),a⟩

variable {A B : Type} [Group A] [Group B] {j : B →* A}
  {π : P.G →* A} {q : Y.extension.G →* B}

theorem preimage_degree (u : P.Unramified (divisor w k) π)
    (v : Y.extension.Unramified (orderedDivisor w k) q)
    (onto : Function.Surjective π) (surj : Function.Surjective q) (inj : Function.Injective j)
    (square : ∀ g, j (q g) = π (Y.forget g))
    (labels : ∀ g, π g ∈ j.range → Y.perm g = 1)
    (t : ℕ) [Fact t.Prime] [CharP k t] (d : ℕ+) (x : B) :
    (∃ a : Point (divisor w k) t d, IsConj ((u.classes t).frob d a) (j x)) ↔
      ∃ a : Point (orderedDivisor w k) t d, IsConj ((v.classes t).frob d a) x := by
  rw [u.at_degree_iff onto,v.at_degree_iff surj]
  constructor
  · rintro ⟨g,hg,e⟩
    have h : g ∈ Y.forget.range := by
      rw [Y.forget_range]
      exact labels g ⟨x⁻¹,by rw [map_inv,← e,inv_inv]⟩
    obtain ⟨b,rfl⟩ := h
    exact ⟨b,(Y.occurrence _).mpr hg,inj (by rw [map_inv,square,e])⟩
  rintro ⟨g,hg,rfl⟩
  exact ⟨_,(Y.occurrence g).mp hg,by rw [map_inv,square]⟩

theorem preimage (u : P.Unramified (divisor w k) π)
    (v : Y.extension.Unramified (orderedDivisor w k) q)
    (onto : Function.Surjective π) (surj : Function.Surjective q) (inj : Function.Injective j)
    (square : ∀ g, j (q g) = π (Y.forget g))
    (labels : ∀ g, π g ∈ j.range → Y.perm g = 1)
    (b : ∃ d : ℕ+, Nonempty (Point (divisor w k) t d))
    (c : ∃ d : ℕ+, Nonempty (Point (orderedDivisor w k) t d)) :
    j ⁻¹' ((u.classes t).tests b).forward = ((v.classes t).tests c).forward := by
  ext x
  rw [Set.mem_preimage,u.forward_iff onto,v.forward_iff surj]
  apply exists_congr
  intro d
  rw [← u.at_degree_iff onto,← v.at_degree_iff surj]
  exact Y.preimage_degree u v onto surj inj square labels _ _ _

/-- The actual arithmetic cover with its two sets of classes. -/
theorem canonical_preimage (b : ∃ d : ℕ+, Nonempty (Point (divisor w k) t d))
    (c : ∃ d : ℕ+, Nonempty (Point (orderedDivisor w k) t d)) :
    ∃ j : Y.extension.Fundamental (orderedDivisor w k) →* P.Fundamental (divisor w k),
      Continuous j ∧ IsOpenMap j ∧ Function.Injective j ∧
        j ⁻¹' (((P.unramified _).classes t).tests b).forward =
          (((Y.extension.unramified _).classes t).tests c).forward := by
  obtain ⟨j,h,o,i,e,k⟩ := Y.inclusion
  exact ⟨j,h,o,i,Y.preimage _ _ (P.surjective_project _) (Y.extension.surjective_project _)
    i e (fun g => (k g).mp) b c⟩

end RootFrame
end CatLib.Frobenius.External.Companion.ColoredCoordinates
