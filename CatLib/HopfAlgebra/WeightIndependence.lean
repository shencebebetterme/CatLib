/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:13:12 +08:00
-/
module

public import CatLib.HopfAlgebra.WeightSpace
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Independence of generalized grouplike weight spaces -/

@[expose] public section
namespace CatLib

open Coradical WithConv Module.End
open scoped Classical
attribute [local instance] Coradical.regularModule Coradical.regularTower

variable {k H : Type*} [Field k] [AddCommGroup H] [Module k H] [Coalgebra k H]
  [Coalgebra.IsCocomm k H]
local notation "A" => WithConv (H →ₗ[k] k)

/-- Every functional acts with its value at the grouplike as generalized
eigenvalue on the corresponding block. -/
theorem weightSpace_le_maxGenEigenspace (g : GroupLike k H) (a : A) :
    weightSpace g ≤ maxGenEigenspace (act a) (a.ofConv g.val) := by
  intro x hx
  obtain ⟨n, hn⟩ := (mem_weightSpace_smul g x).mp hx
  rw [mem_maxGenEigenspace]
  let r := a.ofConv g.val
  have hm : a - r • (1 : A) ∈ weightIdeal g := by
    change a.ofConv g.val - r * Coalgebra.counit (R := k) g.val = 0
    rw [g.isGroupLikeElem_val.counit_eq_one, mul_one, sub_self]
  have hp (m : ℕ) : ((act a - r • (1 : Module.End k H)) ^ m) x =
      ((a - r • (1 : A)) ^ m) • x := by
    induction m with
    | zero => rw [pow_zero, pow_zero, one_smul, Module.End.one_apply]
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ', mul_smul, LinearMap.sub_apply,
        LinearMap.smul_apply, Module.End.one_apply, act_apply, sub_smul, smul_assoc, one_smul]
  exact ⟨n, (hp n).trans (hn _ (Ideal.pow_mem_pow hm n))⟩

/-- Generalized weight spaces for distinct grouplikes form an independent
family. A single coordinate functional separates each block from all the others. -/
theorem iSupIndep_weightSpace (k H : Type*) [Field k] [AddCommGroup H] [Module k H]
    [Coalgebra k H] [Coalgebra.IsCocomm k H] :
    iSupIndep (fun g : GroupLike k H => weightSpace g) := by
  intro g
  let a := groupLikeDelta g
  refine (disjoint_genEigenspace (act a) one_ne_zero ⊤ ⊤).mono ?_ ?_
  · simpa [a, maxGenEigenspace] using weightSpace_le_maxGenEigenspace g a
  · refine iSup_le fun h => iSup_le fun hne => ?_
    simpa [a, hne, maxGenEigenspace] using weightSpace_le_maxGenEigenspace h a

end CatLib
