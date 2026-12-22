/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 20:03:02 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.TwoUnits
public import CatLib.FusionCategory.SuperWitt.CenterTransfer
public import CatLib.FusionCategory.OddSquarefree.Index
public import CatLib.FusionCategory.Finiteness.WeaklyIntegral

/-! # A symmetry on every nonpointed braided category of dimension twice an odd prime -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "B" => invertibles ℂ C
local notation "Z" => centralizerClasses ℂ (⊤ : ObjectProperty C)
variable {q : ℕ} (prime : q.Prime) (large : 2 < q)
    (dim : fusionGlobalFPDim (C := C) ℂ = ((2*q : ℕ) : ℝ))
include prime large dim

theorem center_eq (np : ¬ IsPointedTensorCategory (C := C)) (proper : (Z) ≠ ⊤) :
    (Z) = (B) := by
  have h := integral_twice_prime prime large dim
  have lt : ClosedSimpleClasses.trivial ℂ < (Z) := by
    apply lt_of_le_of_ne (trivial_le _)
    intro e
    have nd : IsMugerNondegenerate C := by
      rw [isMugerNondegenerate_iff_centralizer_top ℂ,centralizer,property_top,e]
    have weak := h.isWeaklyIntegral ℂ
    obtain ⟨r,_⟩ := pseudoUnitary_iff_positiveRibbon.mp
      (IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral weak)
    apply np
    intro X _
    let i := SimpleClass.of X
    suffices IsTensorInvertible i.rep from this.of_iso (SimpleClass.repOfIso X)
    by_contra ni
    have dv := modular_square_dvd_global r (r.isModular_iff_isMugerNondegenerate.mpr nd)
      weak i dim (m := 4) (by rw [nonunit_degree prime large dim i ni]; norm_num)
    obtain ⟨t,ht⟩ := prime.odd_of_ne_two (by omega)
    omega
  by_contra ne
  have low := strictMono_fpDim lt
  have up := strictMono_fpDim (lt_of_le_of_ne (proper_le_units prime large dim _ proper) ne)
  obtain ⟨n,_,e⟩ := ((Z).integral_of_ambient h).globalFPDim_nat
  change (Z).fpDim = n at e
  rw [e,fpDim_trivial] at low
  rw [e,two_units prime large dim np] at up
  have l : 1 < n := by exact_mod_cast low
  have u : n < 2 := by exact_mod_cast up
  omega

theorem symmetrizable (np : ¬ IsPointedTensorCategory (C := C)) :
    OddCrossing.Symmetrizable C := by
  by_cases e : (Z) = ⊤
  · have sym (X Y : C) : Centralizes X Y := by
      have a : (Z).property X := by rw [e,property_top]; trivial
      rw [centralizerClasses_property] at a
      exact a Y trivial
    exact ⟨0,{ symmetry := sym },fun _ _ => rfl⟩
  have eq := center_eq prime large dim np e
  have two : (Z).fpDim = 2 := eq ▸ two_units prime large dim np
  have inc : (Z) ≤ (⊤ : ClosedSimpleClasses ℂ C).centralizer := by
    rw [centralizer,property_top]
  rcases slight_or_center_tannakian (k := ℂ) (C := C) two with slight|tan
  · obtain ⟨s⟩ := (show Nonempty (SuperCenter ℂ C) from slight)
    have big : 2 < fusionGlobalFPDim (C := C) ℂ := by
      rw [dim]
      exact_mod_cast (by omega : 2 < 2*q)
    obtain ⟨i,t,odd,di,out⟩ :=
      s.exists_odd_simple_outside_center (integral_twice_prime prime large dim) big
    have ni : ¬ IsTensorInvertible i.rep := by
      intro inv
      have z : (Z).mem i := by rw [eq]; exact inv
      exact out fun Y => z Y trivial
    rw [nonunit_degree prime large dim i ni] at di
    have ht : 2 = t := by exact_mod_cast di
    exact ((by decide : ¬ Odd 2) (ht.symm ▸ odd)).elim
  · apply OddSquarefree.symmetrizable_of_index (Z) inc tan
      (prime.odd_of_ne_two (by omega)) prime.squarefree
    rw [two,dim,Nat.cast_mul,Nat.cast_ofNat,mul_comm]

end CatLib.SmallGlobal
