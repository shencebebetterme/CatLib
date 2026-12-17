/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:48:53 +08:00
-/
module

public import CatLib.FusionCategory.Grading.NilpotentExtension
public import CatLib.FusionCategory.Pointed.InvertibleSubcategory
public import CatLib.FusionCategory.Dimension.TwoPrimeSimples
public import CatLib.FusionCategory.Dimension.Lagrange

/-! # The centralizer of the pointed part in two-prime dimension

For EGNO 9.15.9 it is convenient to pass directly to the centralizer
of the pointed part. All its invertibles are transparent. Its dimension
divides that of the ambient category and, when it is at most two,
the integral ambient category is nilpotent.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [FusionCategory k C]

theorem IsIntegralFusion.globalFPDim_nat (h : IsIntegralFusion (C := C) k) :
    ∃ n : ℕ, n ≠ 0 ∧ fusionGlobalFPDim (C := C) k = n := by
  let := SimpleClass.fintype k C
  obtain ⟨z,hz⟩ := h.isWeaklyIntegral k
  have pos : 1 ≤ z := by exact_mod_cast (hz ▸ one_le_fusionGlobalFPDim k C)
  exact ⟨z.toNat,by omega,hz.trans (by exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ z)).symm)⟩

/-- In an integral category a single noninvertible simple contributes at least four. -/
theorem IsIntegralFusion.pointed_of_small (h : IsIntegralFusion (C := C) k)
    (small : fusionGlobalFPDim (C := C) k < 4) : IsPointedTensorCategory (C := C) := by
  let := SimpleClass.fintype k C
  intro X simpX
  let i := SimpleClass.of X
  obtain ⟨d,pos,dim⟩ := h.exists_pos_nat i
  have lt : fusionFPDim k i.rep ^ 2 < 4 := by
    rw [fusionGlobalFPDim_numbering k (Equiv.refl (SimpleClass C))] at small
    exact lt_of_le_of_lt (Finset.single_le_sum (f := fun j : SimpleClass C => fusionFPDim k j.rep ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) small
  rw [dim] at lt
  have one : d = 1 := by
    have le : d ^ 2 < 4 := by exact_mod_cast lt
    nlinarith
  exact (tensorInvertible_of_fusionFPDim_sq k i (by rw [dim,one,Nat.cast_one,one_pow])).of_iso
    (SimpleClass.repOfIso X)

variable [Fintype (SimpleClass C)]

namespace ClosedSimpleClasses
variable (S : ClosedSimpleClasses k C)

theorem integral_of_ambient (h : IsIntegralFusion (C := C) k) :
    IsIntegralFusion (C := S.Category) k := by
  intro X
  rw [S.fpDim_obj]
  exact h _

theorem two_prime_dimension [CharZero k] (integral : IsIntegralFusion (C := C) k)
    {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (total : fusionGlobalFPDim (C := C) k = (p ^ a * q ^ b : ℕ)) :
    ∃ i j : ℕ, S.fpDim = (p ^ i * q ^ j : ℕ) := by
  obtain ⟨n,nz,dim⟩ := (S.integral_of_ambient integral).globalFPDim_nat
  change S.fpDim = n at dim
  have dvd := dvd_of_integral_natCast_div (K := ℝ) (a := p ^ a * q ^ b) nz (by
    simpa only [fpIndex,total,dim] using S.fpIndex_isIntegral)
  obtain ⟨x,y,dx,dy,prod⟩ := exists_dvd_and_dvd_of_dvd_mul dvd
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp dx
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hq).mp dy
  exact ⟨i,j,by rw [← prod]; exact dim⟩

/-- One more adjoint step gives nilpotence whenever a nilpotent
subcategory contains the adjoint subcategory. -/
theorem nilpotent_of_adjoint_le (nil : IsNilpotentFusion S.Category)
    (le : adjointSubcategory (⊤ : ObjectProperty C) ≤ S.property) : IsNilpotentFusion C := by
  obtain ⟨n,h⟩ := (TensorConstituents.ofFunctor k S.property.ι).adjoint_tower nil
  rw [TensorConstituents.image_top_eq] at h
  apply CatLib.nilpotent_of_adjoint_le (n := n + 1)
  rw [Function.iterate_succ_apply]
  exact ((adjointSubcategory_mono.iterate n) (le.trans (show S.property ≤ S.property.ι.essImage
    from fun X hx => ⟨⟨X,hx⟩,⟨Iso.refl _⟩⟩))).trans h

end ClosedSimpleClasses

end CatLib
