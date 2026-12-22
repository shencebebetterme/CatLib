/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 22:14:45 +08:00
-/
module

public import CatLib.Models.OddBTwo.Adjoint

/-! # Uniqueness for a fixed eighteenth root -/

@[expose] public section
noncomputable section
namespace CatLib.OddBTwo
open SmallGlobal.Cubic
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {z : ℂ}
open SmallGlobal
open scoped Classical
variable {C D : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C]
    [Category.{0} D] [BraidedFusionCategory ℂ D]
    {r : RibbonStructure C} {r' : RibbonStructure D}

def shift (T : Table r) (j : Fin 3) : Table r where
  modular := T.modular
  A := T.A
  B i := T.B (i+j)
  bij := by
    let e := Equiv.sumCongr (Equiv.refl (Fin 3)) (Equiv.addRight j)
    have eq : Sum.elim T.A (fun i => T.B (i+j)) = Sum.elim T.A T.B ∘ e := by
      funext i; cases i <;> rfl
    rw [eq]
    exact T.bij.comp e.bijective
  unit := T.unit
  q i := T.q (i+j)
  da := T.da
  db i := T.db _
  aa := T.aa
  ab i l := by rw [T.ab,add_assoc]
  bb i l := T.bb _ _
  sm := by
    have h := T.q_shift j
    simpa only [zero_add,add_comm 1 j,add_comm 2 j] using h
  step i := by rw [add_right_comm,T.step]
  cubic i := T.cubic _

variable [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]

theorem Model.normalized (M : Model r z) :
    ∃ T : Table r, twistScalar ℂ r (T.B 0) = (z^4)⁻¹ := by
  obtain ⟨T⟩ := table_of_nine M.global_dim M.nonpointed
  have p := (Green.root M.primitive).2.2
  have e : twistScalar ℂ r (M.weights (labels 3)) = (z^4)⁻¹ :=
    (M.casimir _).trans (twist_table M.primitive 3)
  obtain ⟨i,hi⟩ := T.bij.2 (M.weights (labels 3))
  rw [← hi] at e
  cases i with
  | inl i =>
    have h : twistScalar ℂ r (T.A i)^3 = 1 := by
      obtain ⟨t0,t1,t2,_⟩ := T.twists
      fin_cases i
      · exact (congrArg (· ^ 3) t0).trans (one_pow _)
      · change twistScalar ℂ r (T.A 1)^3 = 1
        rw [t1,← pow_mul]; exact T.primitive.pow_eq_one
      change twistScalar ℂ r (T.A 2)^3 = 1
      rw [t2,← pow_mul,show 6*3 = 9*2 by decide,pow_mul,T.primitive.pow_eq_one,one_pow]
    change twistScalar ℂ r (T.A i) = _ at e
    rw [e] at h
    exact ((by decide : ¬9 ∣ 3) (p.dvd_of_pow_eq_one _ h)).elim
  | inr i =>
    refine ⟨shift T i,?_⟩
    change twistScalar ℂ r (T.B (0+i)) = _
    rw [zero_add]
    exact e

theorem Model.unique (M : Model r z) (N : Model r' z) :
    Nonempty (LinearBraidedEquivalence ℂ C D) := by
  obtain ⟨T,h⟩ := M.normalized
  obtain ⟨U,g⟩ := N.normalized
  exact T.equivalent U (h.trans g.symm)

end CatLib.OddBTwo
