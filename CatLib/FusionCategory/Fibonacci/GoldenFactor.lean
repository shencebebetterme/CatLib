/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 22:47:22 +08:00
-/
module

public import CatLib.FusionCategory.FibonacciAction
public import CatLib.FusionCategory.Finiteness.GrothendieckMaps
public import CatLib.FusionCategory.Fibonacci.Mixed
public import CatLib.FusionCategory.Symmetric.IntegerSpherical
public import CatLib.FusionCategory.MugerIntersection
public import CatLib.FusionCategory.Grading.TannakianClasses

/-! # A golden simple yields a nondegenerate Fibonacci factor -/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci
open CategoryTheory MonoidalCategory GrothendieckRing ClosedSimpleClasses FusionCenter
open scoped Classical goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
variable {C : Type 1} [CategoryTheory.Category.{0} C] [BraidedFusionCategory ℂ C]
    [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ

theorem golden_numbering (i : L) (dim : fusionFPDim ℂ i.rep = φ) :
    ∃ (S : ClosedSimpleClasses ℂ C) (e : Fin 2 ≃ SimpleClass S.Category),
      S.fpDim = (5 + Real.sqrt 5)/2 ∧ IsMugerNondegenerate S.Category ∧
      e 0 = fusionUnitClass ℂ ∧ ∀ l, categoryTable ℂ e 1 1 l = 1 := by
  obtain ⟨j,dj,_,sq⟩ := golden_adjoint ℂ i dim
  have ne : j ≠ u := by
    intro h
    rw [h,fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit] at dj
    exact Real.one_lt_goldenRatio.ne dj
  let B := simpleBasis (C := C) ℂ
  have one : B u = 1 := by
    rw [show B u = of (u).rep from simpleBasis_apply ..,of_iso (fusionUnitClassRepIso ℂ),of_unit]
  have double : B j * B j = B u + B j := by
    rw [one,show B j = of j.rep from simpleBasis_apply ..,← of_tensor,sq]
  have coeff (a b l : L) : (fusionMultiplicity ℂ a.rep b.rep l.rep : ℤ) = B.repr (B a * B b) l := by
    rw [show B a = of a.rep from simpleBasis_apply ..,show B b = of b.rep from simpleBasis_apply ..,
      ← of_tensor]
    exact (GrothendieckRing.repr_of ℂ _ l).symm
  let S : ClosedSimpleClasses ℂ C := .ofTensorClosed ℂ (fun l => l = u ∨ l = j) (.inl rfl) (by
    intro a b l ha hb nz
    by_contra! h
    apply nz
    apply Nat.cast_injective (R := ℤ)
    rw [coeff,Nat.cast_zero]
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
      first | rw [double];simp [h.1.symm,h.2.symm]
            | rw [one,one_mul,← one];simp [h.1.symm]
            | rw [one,one_mul];simp [h.2.symm]
            | rw [one,mul_one];simp [h.2.symm])
  let e : Fin 2 ≃ SimpleClass S.Category := Equiv.trans
    (show Fin 2 ≃ {l : L // S.mem l} from {
      toFun := fun a => if a = 0 then ⟨u,.inl rfl⟩ else ⟨j,.inr rfl⟩
      invFun := fun l => if l.val = u then 0 else 1
      left_inv := by intro a;fin_cases a <;> simp [ne]
      right_inv := by
        rintro ⟨l,hl⟩
        change l = u ∨ l = j at hl
        rcases hl with rfl|rfl <;> simp [ne] }) S.simpleEquiv.symm
  have a : (S.simpleEquiv (e 0)).val = u := by simp [e]
  have b : (S.simpleEquiv (e 1)).val = j := by simp [e]
  refine ⟨S,e,?_,?_,S.simpleEquiv.injective (Subtype.ext (a.trans S.unit_label.symm)),?_⟩
  · have labels : Finset.univ.filter S.mem = {j,u} := by ext l; simp [S,or_comm,ofTensorClosed]
    rw [S.fpDim_eq_sum,labels,Finset.sum_pair ne,dj,fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),
      fusionFPDim_unit,Real.goldenRatio_sq,Real.goldenRatio]
    ring
  · apply S.nondegenerate_iff_inf_centralizer.mpr
    refine le_antisymm ?_ (trivial_le _)
    intro l hl
    have h : l = u ∨ l = j := hl.1
    rcases h with h|rfl
    · exact h
    have sym : S ≤ S.centralizer := by
      intro x hx
      rcases (show x = u ∨ x = l from hx) with rfl|rfl
      · exact S.centralizer.unit
      exact hl.2
    let := S.inheritedSymmetry sym
    let X : S.Category := ⟨l.rep,(S.simple_rep _).mpr hl.1⟩
    obtain ⟨m,hm⟩ := integral_of_symmetric_over ℂ X
    rw [S.fpDim_obj] at hm
    change fusionFPDim ℂ l.rep = (m:ℝ) at hm
    rw [dj] at hm
    have lo : 1 < m := by exact_mod_cast Real.one_lt_goldenRatio.trans_eq hm
    have hi : m < 2 := by exact_mod_cast hm.symm.trans_lt Real.goldenRatio_lt_two
    omega
  · intro l
    unfold categoryTable
    rw [S.multiplicity,b]
    apply Nat.cast_injective (R := ℤ)
    rw [coeff,double,map_add]
    fin_cases l
    · erw [a]
      simp [ne]
    · erw [b]
      simp [ne.symm]

theorem golden_factor (i : L) (dim : fusionFPDim ℂ i.rep = φ) :
    ∃ S : ClosedSimpleClasses ℂ C, S.fpDim = (5 + Real.sqrt 5)/2 ∧
      IsMugerNondegenerate S.Category ∧ Nat.card (SimpleClass S.Category) = 2 ∧
      ∀ p : PivotalStructure S.Category, IsForm p := by
  obtain ⟨S,e,size,nd,o,r⟩ := golden_numbering i dim
  let := SimpleClass.fintype ℂ S.Category
  exact ⟨S,size,nd,by rw [← Nat.card_congr e,Nat.card_fin],fun p => recognition p e o r⟩

end CatLib.Fibonacci
