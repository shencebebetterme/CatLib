/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 20:46:44 +08:00
-/
module

public import CatLib.FusionCategory.Codegree.CharacterBound

/-! # Independent character rows and the equality case of the rank bound -/

@[expose] public section
noncomputable section
namespace CatLib.Codegree
open CategoryTheory MonoidalCategory FusionCenter InducedUnit CharacterProjector
open scoped Classical ComplexConjugate IntermediateField
open IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C

variable {I : Type*} [Fintype I] (χ : I → GrothendieckRing C →+* ℂ)
    (inj : Function.Injective χ)
include inj

theorem independent_rows :
    LinearIndependent ℂ (fun j => fun i : L => χ j (GrothendieckRing.of i.rep)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c rel k
  have h (i : L) : (∑ j, c j * χ j (GrothendieckRing.of i.rep)) = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
      congrFun rel i
  have a : ∑ i : L, (∑ j, c j * χ j (GrothendieckRing.of i.rep)) *
      conj (χ k (GrothendieckRing.of i.rep)) = 0 := by simp [h]
  simp only [Finset.sum_mul,mul_assoc] at a
  rw [Finset.sum_comm,Finset.sum_eq_single_of_mem k (Finset.mem_univ k)] at a
  · rw [← Finset.mul_sum,cross_character,ite_eq_left rfl] at a
    exact (mul_eq_zero.mp a).resolve_right fun z => by
      have p := dualCodegree_positive (χ k)
      rw [z,Complex.zero_re] at p
      exact lt_irrefl _ p
  intro j _ ne
  rw [← Finset.mul_sum,cross_character,ite_eq_right (inj.ne ne),mul_zero]

theorem row_bound : Fintype.card I ≤ Fintype.card (SimpleClass C) := by
  simpa using (independent_rows χ inj).fintype_card_le_finrank

theorem self_dual_of_full_real (full : Fintype.card I = Fintype.card (SimpleClass C))
    (real : ∀ j (i : L), conj (χ j (GrothendieckRing.of i.rep)) = χ j (GrothendieckRing.of i.rep))
    (i : L) : fusionDualClass ℂ i = i := by
  let A : Submodule ℂ (SimpleClass C → ℂ) := {
    carrier := { v | v (fusionDualClass ℂ i) = v i }
    zero_mem' := rfl
    add_mem' := fun {x y} hx hy => congrArg₂ (· + ·) hx hy
    smul_mem' := fun a x hx => congrArg (a * ·) hx }
  have span := (independent_rows χ inj).span_eq_top_of_card_eq_finrank' (by simpa)
  have top : ⊤ ≤ A := by
    rw [← span]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change χ j (GrothendieckRing.of (fusionDualClass ℂ i).rep) = _
    let := simple_rightDual ℂ i.rep
    exact (congrArg (χ j) (GrothendieckRing.of_iso (SimpleClass.repOfIso (i.repᘁ : C)))).trans
      ((character_dual_eq_conjugate (χ j) i).trans (real j i))
  have e : (fun l => if l = i then (1:ℂ) else 0) ∈ A := top trivial
  change (if fusionDualClass ℂ i = i then (1:ℂ) else 0) = (if i = i then 1 else 0) at e
  simpa using e

/-- The expansion of the unit vector against a complete character family. -/
theorem full_unit_column (full : Fintype.card I = Fintype.card (SimpleClass C))
    (i : L) :
    ∑ j, χ j (GrothendieckRing.of i.rep) / dualCodegree (χ j) =
      if i = fusionUnitClass ℂ then 1 else 0 := by
  let u := fusionUnitClass (C := C) ℂ
  let w (l : L) := ∑ j, χ j (GrothendieckRing.of l.rep) / dualCodegree (χ j)
  have span := (independent_rows χ inj).span_eq_top_of_card_eq_finrank' (by simpa)
  have eq (v : L → ℂ) : ∑ l, w l * conj (v l) = conj (v u) := by
    have m : v ∈ Submodule.span ℂ (Set.range (fun j => fun l : L =>
        χ j (GrothendieckRing.of l.rep))) := by rw [span]; trivial
    induction m using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨k,rfl⟩ := hv
      simp only [w,Finset.sum_mul,div_mul_eq_mul_div]
      rw [Finset.sum_comm,Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
      · have nz : dualCodegree (χ k) ≠ 0 := fun z => by
          have p := dualCodegree_positive (χ k)
          simp [z] at p
        rw [← Finset.sum_div,cross_character,ite_eq_left rfl,div_self nz]
        simp [u,GrothendieckRing.of_iso (fusionUnitClassRepIso ℂ)]
      intro j _ h
      rw [← Finset.sum_div,cross_character,ite_eq_right (inj.ne h),zero_div]
    | zero => simp
    | add a b _ _ ha hb => simp only [Pi.add_apply,map_add,mul_add,Finset.sum_add_distrib,ha,hb]
    | smul a b _ hb =>
      simp only [Pi.smul_apply,smul_eq_mul,map_mul]
      simp_rw [mul_left_comm (w _) (conj a)]
      rw [← Finset.mul_sum,hb]
  simpa [eq_comm,u,w] using eq (fun l => if i = l then 1 else 0)

end CatLib.Codegree
