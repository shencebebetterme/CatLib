/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:27:44 +08:00
-/
module

public import CatLib.Modular.WZW.ClosedModule

/-! # Simple modules one level past the first wall

Through level `k+2` the coordinate factorials are nonzero when the
dual Coxeter number exceeds two. This allows the same highest-line
arguments for each simple as in the closed alcove.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Weight
open CategoryTheory QuantumGroup QuantumGroup.Lusztig DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {t : DynkinType} {k : ℕ} (a : Weight t (k+2)) (hk : 1 ≤ k) (hd : 2 < t.dualCoxeter)
local notation "D" => t.quantumDatum k

include hd in
theorem second_factorial (j : Fin t.rank) :
    quantumFactorial ((D).param j) (a.val j) ≠ 0 := by
  rw [Ne, t.quantumFactorial_eq_zero_iff, not_le]
  have h := (t.coord_le_level _ j).trans a.property
  exact lt_of_lt_of_le (show a.val j < k + t.dualCoxeter by omega)
    (Nat.le_mul_of_pos_left _ (Nat.div_pos
      (Nat.le_of_dvd t.lacing_pos (t.d_dvd_lacing j)) (t.d_pos j)))

/-- The module and its divided powers use parameter `k`, including beyond the first wall. -/
def secondModule : t.TypeOneModules k :=
  let r := t.realizable_labels k hk a.val
  ⟨r.integralSimpleModule (a.second_factorial hd),r.integralSimpleModule_integral (a.second_factorial hd)⟩

instance simple_second_underlying : Simple (a.secondModule hk hd).obj :=
  (t.realizable_labels k hk a.val).simple_integralSimpleModule (a.second_factorial hd)

instance simple_second : Simple (a.secondModule hk hd) := by
  have : Simple ((typeOne (D)).ι.obj (a.secondModule hk hd)) := a.simple_second_underlying hk hd
  exact (typeOne (D)).ι.simple_of_simple_obj _

abbrev secondVector : (a.secondModule hk hd).obj.obj.V :=
  (t.realizable_labels k hk a.val).simple.choose_spec.2.choose

theorem secondVector_highest :
    GradedHighest a.val (a.secondModule hk hd).obj (a.secondVector hk hd) :=
  (t.realizable_labels k hk a.val).integralSimpleModule_highest (a.second_factorial hd)

theorem second_top : ProbeTop (a.secondModule hk hd) a.degree :=
  ProbeTop.simple (a.secondVector_highest hk hd) (a.second_factorial hd)

/-- Inside the alcove this is the original type-one module. -/
theorem secondModule_eq (ha : t.level a.val ≤ k) :
    a.secondModule hk hd = Weight.integrableModule (t := t) (k := k) ⟨a.val, ha⟩ := rfl

theorem iso_second_of_highest {X : t.TypeOneModules k} [Simple X] {x : X.obj.obj.V}
    (hx : GradedHighest a.val X.obj x) : Nonempty (X ≅ a.secondModule hk hd) := by
  let : Simple X.obj := simple_underlying X
  obtain ⟨e,_,_⟩ := a.existsUnique_topIso_of_factorial (a.second_factorial hd) hx
    (a.secondVector_highest hk hd)
  exact ⟨(typeOne (D)).isoMk e⟩

theorem second_selfExtension_split {X : t.TypeOneModules k}
    (i : a.secondModule hk hd ⟶ X) (p : X ⟶ a.secondModule hk hd) (z : i ≫ p = 0)
    (h : (ShortComplex.mk i p z).ShortExact) : IsSplitEpi p :=
  a.selfExtension_split_of_factorial (a.second_factorial hd) (A := a.secondModule hk hd)
    (a.secondVector_highest hk hd) h

/-- The construction also restricts to the previous closed layer. -/
theorem secondModule_closed (ha : t.level a.val ≤ k+1) :
    a.secondModule hk hd = Weight.closedModule (t := t) (k := k) ⟨a.val,ha⟩ hk := rfl

end CatLib.WZW.Weight
