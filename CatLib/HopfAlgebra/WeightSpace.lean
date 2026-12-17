/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:12:06 +08:00
-/
module

public import CatLib.HopfAlgebra.SkewPrimitiveFiltration
public import Mathlib.Algebra.Module.Torsion.Basic

/-! # Generalized weights of a cocommutative coalgebra

The regular right coaction induces an action of the convolution dual. For
a grouplike `g`, its generalized weight space is the union of the submodules
annihilated by powers of the ideal of functionals vanishing at `g`.
-/

@[expose] public section
noncomputable section
namespace CatLib

open WithConv Coradical finiteRational
attribute [local instance] Coradical.regularModule Coradical.regularTower

variable {k H : Type*} [Field k] [AddCommGroup H] [Module k H] [Coalgebra k H]
local notation "A" => WithConv (H →ₗ[k] k)

/-- The ideal of all linear functionals vanishing at a given grouplike. -/
def weightIdeal (g : GroupLike k H) : Ideal A where
  carrier := {a | a.ofConv g.val = 0}
  add_mem' {a b} ha hb := by
    change a.ofConv g.val + b.ofConv g.val = 0
    rw [show a.ofConv g.val = 0 from ha, show b.ofConv g.val = 0 from hb, add_zero]
  zero_mem' := rfl
  smul_mem' a b hb := by
    change (a * b).ofConv g.val = 0
    rw [← eval_smul, convDual_smul_groupLike, show b.ofConv g.val = 0 from hb, zero_smul,
      map_zero]

theorem mem_weightIdeal (g : GroupLike k H) (a : A) :
    a ∈ weightIdeal g ↔ a.ofConv g.val = 0 := Iff.rfl

variable [Coalgebra.IsCocomm k H]

/-- The generalized weight space of the regular comodule at `g`. -/
def weightSpace (g : GroupLike k H) : Submodule k H :=
  (⨆ n : ℕ, Submodule.torsionBySet A H ↑(weightIdeal g ^ n)).restrictScalars k

theorem mem_weightSpace_smul (g : GroupLike k H) (x : H) :
    x ∈ weightSpace g ↔ ∃ n : ℕ, ∀ a ∈ weightIdeal g ^ n, a • x = 0 := by
  have h : Monotone (fun n : ℕ => Submodule.torsionBySet A H ↑(weightIdeal g ^ n)) :=
    fun i j h => Submodule.torsionBySet_le_torsionBySet_pow i j h (weightIdeal g)
  rw [weightSpace, Submodule.restrictScalars_mem, Submodule.mem_iSup_of_directed _ h.directed_le]
  simp only [Submodule.mem_torsionBySet_iff, Subtype.forall, SetLike.mem_coe]

theorem mem_weightSpace (g : GroupLike k H) (x : H) :
    x ∈ weightSpace g ↔ ∃ n : ℕ, ∀ a ∈ weightIdeal g ^ n,
      contract H a.ofConv (Coalgebra.comul (R := k) x) = 0 := mem_weightSpace_smul g x

theorem smul_mem_weightSpace (g : GroupLike k H) (a : A) {x : H} (hx : x ∈ weightSpace g) :
    a • x ∈ weightSpace g :=
  (⨆ n : ℕ, Submodule.torsionBySet A H ↑(weightIdeal g ^ n)).smul_mem a hx

theorem groupLike_mem_weightSpace (g : GroupLike k H) : g.val ∈ weightSpace g := by
  refine (mem_weightSpace_smul g g.val).mpr ⟨1, ?_⟩
  rw [Submodule.pow_one]
  intro a ha
  rw [convDual_smul_groupLike, (mem_weightIdeal g a).mp ha, zero_smul]

end CatLib
