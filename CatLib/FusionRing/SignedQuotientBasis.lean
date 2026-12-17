/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:59:28 +08:00
-/
module

public import CatLib.FusionRing.CentralInvolution
public import Mathlib.LinearAlgebra.Basis.Basic

/-! # An integral basis for the negative quotient of a paired basis -/

@[expose] public section
noncomputable section
namespace CatLib.CentralInvolution
variable {R I : Type*} [Ring R] [Fintype I]

/-- If a central involution exchanges paired basis elements, the negative
quotient is free over the integers on the positive representatives. -/
theorem exists_signedQuotientBasis (B : Module.Basis (Bool × I) ℤ R) (ε : R)
    (central : ∀ x, Commute ε x) (square : ε^2=1)
    (toggle : ∀ i, B (false,i) * ε = B (true,i)) :
    ∃ D : Module.Basis I ℤ (quotient (ε+1)), ∀ i, D i = quotientMap (ε+1) (B (false,i)) := by
  classical
  let q := quotientMap (ε+1)
  let v := fun i => q (B (false,i))
  have neg (i : I) : q (B (true,i)) = -v i := by
    rw [←toggle,map_mul,show q ε = -1 from quotientMap_add_one _,mul_neg_one]
  have independent : LinearIndependent ℤ v := by
    apply linearIndependent_iff'.mpr
    intro s g relate j hj
    let x := ∑ i ∈ s, g i • B (false,i)
    have vanish : q x = 0 := by simpa only [x,map_sum,map_zsmul] using relate
    have member : x ∈ TwoSidedIdeal.span ({ε+1} : Set R) :=
      (TwoSidedIdeal.span ({ε+1} : Set R)).ringCon.eq.mp vanish
    have ann : x*(ε-1) = 0 := mul_eq_zero_of_mem_span
      (fun y => (central y).sub_left (Commute.one_left y))
      (by noncomm_ring [show ε*ε=1 by simpa only [pow_two] using square]) member
    have same : x*ε = x := sub_eq_zero.mp (by simpa only [mul_sub,mul_one] using ann)
    have coord := congrArg (B.coord (false,j)) same
    simp only [x,Finset.sum_mul,smul_mul_assoc,toggle,map_sum,map_smul,Module.Basis.coord_apply,
      Module.Basis.repr_self_apply] at coord
    simpa [hj] using coord.symm
  have span : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    intro z _
    obtain ⟨x,rfl⟩ := (TwoSidedIdeal.span ({ε+1} : Set R)).ringCon.mk'_surjective z
    change q x ∈ _
    rw [←B.sum_repr x,map_sum]
    apply Submodule.sum_mem
    rintro ⟨b,i⟩ _
    rw [map_zsmul]
    apply Submodule.smul_mem
    have pos : v i ∈ Submodule.span ℤ (Set.range v) := Submodule.subset_span ⟨i,rfl⟩
    cases b
    · exact pos
    · rw [neg]
      exact Submodule.neg_mem _ pos
  exact ⟨Module.Basis.mk independent span,Module.Basis.mk_apply _ _⟩

end CatLib.CentralInvolution
