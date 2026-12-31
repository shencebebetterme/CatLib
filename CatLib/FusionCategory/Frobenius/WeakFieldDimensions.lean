/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:35:07 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.PivotalDivisibility
public import CatLib.FusionCategory.Frobenius.Corollary13
public import CatLib.FusionCategory.Grading.PrimePowerTransfer

/-! # Weakly integral fusion dimensions and 1-Isaacs over characteristic zero

A complex realization with the same fusion table preserves the real
Frobenius–Perron dimensions. For a pivotal quotient the character values
can be taken in the given field itself.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Fields
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

theorem character_integral {L : Type*} [CommRing L] (χ : GrothendieckRing C →+* L)
    (x : GrothendieckRing C) : IsIntegral ℤ (χ x) := by
  let := SimpleClass.fintype k C
  let : Module.Finite ℤ (GrothendieckRing C) := Module.Finite.of_basis (simpleBasis (C := C) k)
  exact (IsIntegral.of_finite ℤ x).map χ.toIntAlgHom

theorem NormDivisibility.isaacs (h : NormDivisibility k C)
    (p : PivotalStructure C) (χ : GrothendieckRing C →+* k) (X : C) [Simple X]
    (x : GrothendieckRing C) :
    IsIntegral ℤ (TensorCategory.globalDim k C * χ x / pivotalDimension k p X) := by
  rw [← div_mul_eq_mul_div]
  exact (h.pivotal p X).mul (character_integral k χ x)

variable [CharZero k] (spec : Palcoux.Proposition41)
include spec

theorem weak_dimension (weak : IsWeaklyIntegralFusion (C := C) k) (X : C) [Simple X] :
    IsIntegral ℤ (fusionGlobalFPDim (C := C) k / fusionFPDim k X) := by
  obtain ⟨D,_,_,e,_,dim,glob,_⟩ := FusionCategory.exists_complex_simpleClasses k C
  let := SimpleClass.fintype ℂ D
  obtain ⟨n,hn⟩ := weak
  have hd : IsWeaklyIntegralFusion (C := D) ℂ := ⟨n,glob.symm.trans hn⟩
  rw [glob,← fusionFPDim_iso k (SimpleClass.repOfIso X),dim]
  exact (Palcoux.divisibility_of_proposition41 spec D).fpDim
    (IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral hd) _

theorem based_ring {I R : Type*} [Fintype I] [Ring R] {B : BasedRingData I R}
    (Q : Categorification B k C) (weak : B.IsWeaklyIntegral) (i : I) :
    IsIntegral ℤ (B.globalFPDim / B.fpDim (B.basis i)) := by
  have g : B.globalFPDim = fusionGlobalFPDim (C := C) k := by
    rw [fusionGlobalFPDim_numbering k Q.indices]
    exact Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) (Q.fpDim_basis j)
  obtain ⟨n,h⟩ := weak
  rw [g,Q.fpDim_basis]
  exact weak_dimension k spec ⟨n,g.symm.trans h⟩ _

theorem degree_dvd (X : C) [Simple X] {d N : ℕ} (hd : fusionFPDim k X = d)
    (hN : fusionGlobalFPDim (C := C) k = N) : d ∣ N := by
  have h := weak_dimension k spec ⟨N,by rw [hN,Int.cast_natCast]⟩ X
  have p := fusionFPDim_pos_of_nonzero k X (Simple.not_isZero X)
  rw [hN,hd] at h
  rw [hd] at p
  exact dvd_of_integral_natCast_div (by exact_mod_cast p.ne') h

theorem based_degree_dvd {I R : Type*} [Fintype I] [Ring R] {B : BasedRingData I R}
    (Q : Categorification B k C) (i : I) {d N : ℕ} (hd : B.fpDim (B.basis i) = d)
    (hN : B.globalFPDim = N) : d ∣ N := by
  apply degree_dvd k spec (Q.indices i).rep ((Q.fpDim_basis i).symm.trans hd)
  rw [fusionGlobalFPDim_numbering k Q.indices,← hN]
  exact Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) (Q.fpDim_basis j).symm

end CatLib.Frobenius.Fields
