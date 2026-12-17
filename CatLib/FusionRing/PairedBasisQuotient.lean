/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:50:04 +08:00
-/
module

public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.Congruence.Hom
public import Mathlib.LinearAlgebra.Basis.Defs

/-! # Identifying two lifts of an integral basis label -/

@[expose] public section
noncomputable section
namespace CatLib
variable {R S I : Type*} [Ring R] [Ring S]

/-- If forgetting a sign identifies pairs of basis elements, imposing ε=1
gives exactly the target ring. Right multiplication by ε is only required
on the positive lifts. Neither commutativity nor division by two is needed. -/
theorem exists_pairedBasisQuotientEquiv (B : Module.Basis (Bool × I) ℤ R)
    (D : Module.Basis I ℤ S) (ε : R) (f : R →+* S)
    (forget : ∀ b i, f (B (b,i)) = D i) (unit : f ε = 1)
    (toggle : ∀ i, B (false,i) * ε = B (true,i)) :
    let J := TwoSidedIdeal.span ({ε-1} : Set R)
    ∃ φ : J.ringCon.Quotient ≃+* S, ∀ x, φ (J.ringCon.mk' x) = f x := by
  classical
  intro J
  let q := J.ringCon.mk'
  have incl : J ≤ TwoSidedIdeal.ker f := TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr
    ((TwoSidedIdeal.mem_ker f).mpr (by rw [map_sub,unit,map_one,sub_self])))
  let φ := J.ringCon.lift f (show J.ringCon ≤ RingCon.ker f from
    fun x y h => (TwoSidedIdeal.ker_ringCon f).mp (((TwoSidedIdeal.ker f).rel_iff x y).mpr
      (incl ((J.rel_iff x y).mp h))))
  have val (x) : φ (q x) = f x := rfl
  let L := D.constr ℤ (fun i => q (B (false,i)))
  have e : q ε = 1 := by
    rw [← q.map_one]
    exact Quotient.sound' ((J.rel_iff _ _).mpr (TwoSidedIdeal.subset_span (Set.mem_singleton _)))
  have left : L.comp f.toIntLinearMap = q.toIntLinearMap := by
    apply B.ext
    rintro ⟨b,i⟩
    change L (f (B (b,i))) = q (B (b,i))
    rw [forget,D.constr_basis]
    cases b with
    | false => rfl
    | true => rw [←toggle,map_mul,e,mul_one]
  have right : φ.toIntLinearMap.comp L = LinearMap.id := by
    apply D.ext
    intro i
    change φ (L (D i)) = D i
    rw [D.constr_basis,val,forget]
  have inv : Function.LeftInverse L φ := by
    intro x
    obtain ⟨y,rfl⟩ := J.ringCon.mk'_surjective x
    exact DFunLike.congr_fun left y
  exact ⟨RingEquiv.ofBijective φ ⟨inv.injective, fun y => ⟨L y,DFunLike.congr_fun right y⟩⟩,val⟩

end CatLib
