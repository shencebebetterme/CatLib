/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:59:17 +08:00
-/
module

public import CatLib.Modular.WZW.ProbeTop
public import CatLib.Modular.WZW.AlcoveSelfExtension

/-! # The simple modules in the closed shifted alcove

Labels bounded by `k+1` are realized at parameter `k`. Their simple
coordinates still have nonzero quantum factorial. The extra labels are
precisely the first affine wall.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Weight
open CategoryTheory QuantumGroup QuantumGroup.Lusztig DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {t : DynkinType} {k : ℕ} (a : Weight t (k+1)) (hk : 1 ≤ k)
local notation "D" => t.quantumDatum k

theorem closed_factorial (j : Fin t.rank) :
    quantumFactorial ((D).param j) (a.val j) ≠ 0 := by
  rw [Ne, t.quantumFactorial_eq_zero_iff, not_le]
  have h := (t.coord_le_level _ j).trans a.property
  have := t.one_lt_dualCoxeter
  exact lt_of_lt_of_le (show a.val j < k + t.dualCoxeter by omega)
    (Nat.le_mul_of_pos_left _ (Nat.div_pos
      (Nat.le_of_dvd t.lacing_pos (t.d_dvd_lacing j)) (t.d_pos j)))

/-- The module and its divided powers use parameter `k`, including on the first wall. -/
def closedModule : t.TypeOneModules k :=
  let r := t.realizable_labels k hk a.val
  ⟨r.integralSimpleModule a.closed_factorial,r.integralSimpleModule_integral a.closed_factorial⟩

instance simple_closed_underlying : Simple (a.closedModule hk).obj :=
  (t.realizable_labels k hk a.val).simple_integralSimpleModule a.closed_factorial

instance simple_closed : Simple (a.closedModule hk) := by
  have : Simple ((typeOne (D)).ι.obj (a.closedModule hk)) := a.simple_closed_underlying hk
  exact (typeOne (D)).ι.simple_of_simple_obj _

abbrev closedVector : (a.closedModule hk).obj.obj.V :=
  (t.realizable_labels k hk a.val).simple.choose_spec.2.choose

theorem closedVector_highest :
    GradedHighest a.val (a.closedModule hk).obj (a.closedVector hk) :=
  (t.realizable_labels k hk a.val).integralSimpleModule_highest a.closed_factorial

theorem closed_top : ProbeTop (a.closedModule hk) a.degree :=
  ProbeTop.simple (a.closedVector_highest hk) a.closed_factorial

/-- Inside the alcove this is the original type-one module. -/
theorem closedModule_eq (ha : t.level a.val ≤ k) :
    a.closedModule hk = Weight.integrableModule (t := t) (k := k) ⟨a.val, ha⟩ := rfl

theorem iso_closed_of_highest {X : t.TypeOneModules k} [Simple X] {x : X.obj.obj.V}
    (hx : GradedHighest a.val X.obj x) : Nonempty (X ≅ a.closedModule hk) := by
  let : Simple X.obj := simple_underlying X
  obtain ⟨e,_,_⟩ := a.existsUnique_topIso_of_factorial a.closed_factorial hx
    (a.closedVector_highest hk)
  exact ⟨(typeOne (D)).isoMk e⟩

theorem closed_selfExtension_split {X : t.TypeOneModules k}
    (i : a.closedModule hk ⟶ X) (p : X ⟶ a.closedModule hk) (z : i ≫ p = 0)
    (h : (ShortComplex.mk i p z).ShortExact) : IsSplitEpi p :=
  a.selfExtension_split_of_factorial a.closed_factorial (A := a.closedModule hk)
    (a.closedVector_highest hk) h

end CatLib.WZW.Weight
