/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 21:06:09 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.CubicOrientation

/-! # The full dimension-nine S-matrix -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal.Cubic
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
variable {r : RibbonStructure C}
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "f" => (fun i : SimpleClass C => fusionFPDim ℂ (SimpleClass.rep i))
local notation "F" => (fusionGlobalFPDim (C := C) ℂ:ℂ)

def sign : Fin 3 → ℂ := ![1,-1,1]

structure Table (r : RibbonStructure C) where
  modular : r.IsModular ℂ
  A : Fin 3 → SimpleClass C
  B : Fin 3 → SimpleClass C
  bij : Function.Bijective (Sum.elim A B)
  unit : A 0 = fusionUnitClass ℂ
  q : Fin 3 → ℂ
  da : ∀ i, ribbonSimpleDimension r (A i) = sign i
  db : ∀ i, ribbonSimpleDimension r (B i) = q i
  aa : ∀ i j, r.sMatrix ℂ (A i) (A j) = sign i * sign j
  ab : ∀ i j, r.sMatrix ℂ (A i) (B j) = sign i * q (i+j)
  bb : ∀ i j, r.sMatrix ℂ (B i) (B j) = 1
  sm : q 0 + q 1 + q 2 = 0
  step : ∀ i, q (i+1) = q i ^ 2 - 2
  cubic : ∀ i, q i ^ 3 - 3 * q i + 1 = 0

namespace Frame

theorem table (H : Frame r) : Nonempty (Table r) := by
  obtain ⟨k,nk,hk⟩ := H.follows
  let w (i : Fin 3) := i*k
  have zero : w 0 = 0 := zero_mul _
  have one : w 1 = k := one_mul _
  have two : w 2 = k+k := by rcases nk with rfl|rfl <;> rfl
  have add (i j : Fin 3) : w (i+j) = w i + w j := add_mul _ _ _
  have bij : Function.Bijective w := by
    rcases nk with rfl|rfl <;> unfold w <;> decide
  have phase (i : Fin 3) : H.phase u (w i) = Cubic.sign i := by
    fin_cases i
    · change H.phase u (w 0) = 1
      rw [zero]; rfl
    · change H.phase u (w 1) = -1
      rw [one,H.sign_next hk]
    change H.phase u (w 2) = 1
    rw [two,H.sign_last nk hk]
  refine ⟨⟨H.modular,H.A ∘ w,H.B ∘ w,?_,?_,H.q ∘ w,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · let e := Equiv.ofBijective w bij
    have eq : Sum.elim (H.A ∘ w) (H.B ∘ w) = ⇑((e.sumCongr e).trans H.labels) := by
      funext i
      cases i <;> rfl
    rw [eq]
    exact Equiv.bijective _
  · rw [Function.comp_apply,zero]; rfl
  · intro i
    exact (H.dim_A _).trans (phase i)
  · exact fun i => H.dim_B _
  · intro i j
    simp only [Function.comp_apply,H.entry_AA,phase]
  · intro i j
    simp only [Function.comp_apply,H.entry_AB,phase,H.phase_B,mul_one,add]
  · exact fun i j => (H.entry_BB _ _).trans H.bottom_one
  · change H.q (w 0) + H.q (w 1) + H.q (w 2) = 0
    rw [zero,one,two,hk,H.third nk hk]
    change d H.b + _ + _ = 0
    ring
  · intro i
    simp only [Function.comp_apply,add,one,← H.add_q,hk,map_sub,map_pow,map_ofNat]
  intro i
  have h := congrArg (H.aut (w i)) H.cubic
  simp only [map_add,map_sub,map_pow,map_mul,map_ofNat,map_one,map_zero] at h
  exact h

end Frame

theorem table_of_nine (dim : (∑ i, d i ^ 2) = 9) (np : ¬ IsPointedTensorCategory (C := C)) :
    Nonempty (Table r) := (exists_frame dim np).some.table

end CatLib.SmallGlobal.Cubic
