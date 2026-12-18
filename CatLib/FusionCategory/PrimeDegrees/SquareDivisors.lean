/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:57:03 +08:00
-/
module

public import CatLib.FusionCategory.PrimeDegrees.Solvability
public import CatLib.FusionCategory.Finiteness.WeaklyIntegral
public import CatLib.FusionCategory.Grading.TwoPrimeAdjoint
public import Mathlib.Data.Nat.Squarefree

/-! # Square divisors of weakly integral nondegenerate categories -/

@[expose] public section
noncomputable section
namespace CatLib.PrimeDegrees
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
open ClosedSimpleClasses FusionSeries
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 950000
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type 1} [CategoryTheory.Category.{0} C] [BraidedFusionCategory k C] {p : ℕ}
open FusionCenter

theorem square_dvd (nd : IsMugerNondegenerate C) {N d : ℕ}
    (size : fusionGlobalFPDim (C := C) k = N)
    (i : SimpleClass C) (dim : fusionFPDim k i.rep ^ 2 = d) : d ∣ N := by
  obtain ⟨D,c,f,⟨r⟩⟩ := BraidedFusionCategory.exists_complex_form k C
  let := SimpleClass.fintype ℂ D
  have h := r.globalFPDim.symm.trans size
  have w : IsWeaklyIntegralFusion (C := D) ℂ := ⟨N, by rw [h,Int.cast_natCast]⟩
  obtain ⟨t,_⟩ := pseudoUnitary_iff_positiveRibbon.mp
    (IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral w)
  exact modular_square_dvd_global t (t.isModular_iff_isMugerNondegenerate.mpr
    (r.nondegenerate_iff.mp nd)) w (r.labels i) h (by rw [← r.fpDim,dim])

/-- Natale, Corollary 7.3. -/
theorem solvable_of_prime_squarefree (nd : IsMugerNondegenerate C)
    {a c : ℕ} (hp : p.Prime) (sq : Squarefree c)
    (size : fusionGlobalFPDim (C := C) k = (p ^ a * c : ℕ)) : IsSolvableFusion k C := by
  apply solvable (k := k) ⟨(p ^ a * c : ℕ),by rw [Int.cast_natCast,size]⟩ hp
  intro i n d
  have dvd := square_dvd nd size i (d := n * n) (by rw [d,pow_two,Nat.cast_mul])
  obtain ⟨m,_,e⟩ := (Nat.dvd_prime_pow hp).mp (sq.dvd_of_squarefree_of_mul_dvd_mul_left dvd)
  exact ⟨m,e⟩

/-- The restriction on integral simple degrees used in the two-prime argument. -/
def Supported (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C]
    [FusionCategory k C] (b : ℕ) : Prop :=
  ∀ i : SimpleClass C, ∀ n : ℕ, fusionFPDim k i.rep = n → n ∣ b

variable [Fintype (SimpleClass C)]

theorem supported_subcategory (nd : IsMugerNondegenerate C) {N b : ℕ}
    (size : fusionGlobalFPDim (C := C) k = N) (bound : ∀ m : ℕ, m ^ 2 ∣ N → m ∣ b)
    (S : ClosedSimpleClasses k C) : Supported k S.Category b := by
  intro i n d
  rw [S.fpDim_obj,fusionFPDim_iso k (S.underlyingRepIso i).symm] at d
  exact bound n (square_dvd nd size _ (by rw [d,Nat.cast_pow]))

end CatLib.PrimeDegrees
