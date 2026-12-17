/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:23:25 +08:00
-/
module

public import CatLib.HopfAlgebra.CoradicalRadical

/-! # Grouplikes and skew primitives in the first two coradical stages

The coordinate functionals on the grouplike span extend to the whole
coalgebra. Only their values on grouplikes are prescribed. These calculations
do not need pointedness or finite-dimensionality.
-/

@[expose] public section
noncomputable section
namespace CatLib
open WithConv finiteRational Coalgebra
open scoped Classical TensorProduct

variable {k C : Type*} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
local notation "A" => WithConv (C →ₗ[k] k)

theorem exists_groupLikeDelta (g : GroupLike k C) :
    ∃ f : C →ₗ[k] k, ∀ h : GroupLike k C, f h.val = if h = g then 1 else 0 := by
  have li : LinearIndependent k (fun h : GroupLike k C => h.val) := linearIndep_groupLikeVal
  let p := (Finsupp.lapply g).comp li.repr
  obtain ⟨f, hf⟩ := p.exists_extend
  refine ⟨f, fun h => ?_⟩
  let x : Submodule.span k (Set.range (fun t : GroupLike k C => t.val)) :=
    ⟨h.val, Submodule.subset_span ⟨h, rfl⟩⟩
  have he : f h.val = li.repr x g := LinearMap.congr_fun hf x
  rw [he, li.repr_eq_single h x rfl, Finsupp.single_apply]

/-- A chosen extension of the coordinate functional at a grouplike. -/
def groupLikeDelta (g : GroupLike k C) : A := toConv (exists_groupLikeDelta g).choose

@[simp] theorem groupLikeDelta_apply (g h : GroupLike k C) :
    (groupLikeDelta g).ofConv h.val = if h = g then 1 else 0 :=
  (exists_groupLikeDelta g).choose_spec h

attribute [local instance] Coradical.regularModule Coradical.regularTower

theorem convDual_smul_groupLike (a : A) (g : GroupLike k C) :
    a • g.val = a.ofConv g.val • g.val := by
  change contract C a.ofConv (Coalgebra.comul g.val) = _
  rw [g.isGroupLikeElem_val.comul_eq_tmul_self, contract_tmul]

theorem convDual_pow_groupLike (a : A) (g : GroupLike k C) (n : ℕ) :
    (a ^ n).ofConv g.val = (a.ofConv g.val) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact g.isGroupLikeElem_val.counit_eq_one
  | succ n ih =>
    rw [pow_succ, ← Coradical.eval_smul, convDual_smul_groupLike, map_smul, ih,
      smul_eq_mul, pow_succ']

/-- The radical vanishes at every grouplike by local nilpotence. -/
theorem eval_groupLike_of_mem_jacobson (g : GroupLike k C) {a : A}
    (ha : a ∈ Ring.jacobson A) : a.ofConv g.val = 0 := by
  obtain ⟨n, hn⟩ := coalgebraCoradicalFiltration_exhaustive k C g.val
  have hz := (mem_coalgebraCoradicalFiltration k C n g.val).mp hn _ (Ideal.pow_mem_pow ha (n + 1))
  rw [convDual_pow_groupLike] at hz
  exact eq_zero_of_pow_eq_zero hz

theorem groupLike_mem_coradical_zero (g : GroupLike k C) :
    g.val ∈ coalgebraCoradicalFiltration k C 0 := by
  rw [mem_coalgebraCoradicalFiltration, zero_add, Submodule.pow_one]
  exact fun _ => eval_groupLike_of_mem_jacobson g

/-- Every skew primitive belongs to C₁, the first inclusion in EGNO 1.13.6. -/
theorem skewPrimitive_mem_coradical_one {g h : GroupLike k C} {x : C}
    (hx : IsSkewPrimitiveElem k g.val h.val x) : x ∈ coalgebraCoradicalFiltration k C 1 := by
  apply (Coradical.mem_succ_iff 0 x).mpr
  intro a ha
  change contract C a.ofConv (Coalgebra.comul x) ∈ _
  rw [hx.comul_eq_tmul_add_tmul, map_add, contract_tmul, contract_tmul,
    eval_groupLike_of_mem_jacobson h ha, zero_smul, add_zero]
  exact Submodule.smul_mem _ _ (groupLike_mem_coradical_zero g)

end CatLib
