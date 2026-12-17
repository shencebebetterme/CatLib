/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:15:21 +08:00
-/
module

public import CatLib.HopfAlgebra.Cartier.Filtration
public import CatLib.HopfAlgebra.Cartier.Contractions
public import CatLib.HopfAlgebra.Connected

/-! # The identity block in the Cartier–Gabriel–Kostant theorem

The word filtration is contained in the weight filtration at 1.
Conversely the induction in EGNO 5.10.2 applies to each weight stage.
We use the filtered doubling argument directly, before taking the
associated graded of the enveloping algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cartier

open WithConv Coalgebra Coradical finiteRational TensorProduct Primitive
attribute [local instance] Coradical.regularModule Coradical.regularTower
set_option backward.isDefEq.respectTransparency false

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Coalgebra.IsCocomm k H]
local notation "A" => WithConv (H →ₗ[k] k)
local notation "G" => GroupLike k H

local notation "L" => skewPrimitive k (1 : H) 1
local notation "P" => primitiveAlgebra k H

omit [IsCocomm k H] in
theorem contract_reduced (a : A) (x : H) :
    contract H a.ofConv (reducedComul k x) = a • x - (a.ofConv x • 1 + a.ofConv 1 • x) := by
  rw [reducedComul_apply, map_sub, map_add, contract_tmul, contract_tmul]
  rfl

omit [IsCocomm k H] in
theorem level_of_word {n : ℕ} {x : H} (hx : x ∈ words L n) :
    AtLevel (1 : G) (n + 1) x := by
  induction n generalizing x with
  | zero =>
    rw [words_zero] at hx
    obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hx
    rw [Algebra.algebraMap_eq_smul_one, level_succ]
    intro a ha
    rw [level_zero, smul_comm a r]
    have h := convDual_smul_groupLike a (1 : G)
    rw [(mem_weightIdeal _ _).mp ha, zero_smul, GroupLike.val_one] at h
    rw [h, smul_zero]
  | succ n ih =>
    rw [level_succ]
    intro a ha
    apply ih
    have h := contract_mem (reducedComul_mem_words («L» := L) (fun _ h => h) hx) a.ofConv
    have ha' : a.ofConv 1 = 0 := ha
    rw [contract_reduced, ha', zero_smul, add_zero] at h
    have h1 : (1 : H) ∈ words L 0 := by
      rw [words_zero]
      exact Submodule.mem_one.mpr ⟨1, map_one _⟩
    simpa only [sub_add_cancel] using (words L n).add_mem h
      ((words L n).smul_mem (a.ofConv x) (words_mono L (Nat.zero_le n) h1))

theorem weight_of_mem_primitiveAlgebra {x : H} (hx : x ∈ P) : x ∈ weightSpace (1 : G) := by
  obtain ⟨n, hn⟩ := exists_mem_words («L» := L) hx
  exact (mem_weightSpace_smul _ _).mpr ⟨n + 1, level_of_word hn⟩

variable [CharZero k]

theorem mem_primitiveAlgebra_of_level {n : ℕ} {x : H} (hx : AtLevel (1 : G) n x) :
    x ∈ P := by
  induction n generalizing x with
  | zero => rw [(level_zero _ _).mp hx]; exact (P).zero_mem
  | succ n ih =>
    apply mem_primitiveAlgebra_of_reducedComul k
    apply mem_square_of_contract
    · rw [reducedComul_apply, map_sub, comm_comul, map_add, comm_tmul, comm_tmul, add_comm]
    intro f
    let a := toConv f
    let b : A := a - f 1 • (1 : A)
    have hb : b ∈ weightIdeal (1 : G) := by
      change f 1 - f 1 * counit (R := k) (1 : H) = 0
      rw [Bialgebra.counit_one, mul_one, sub_self]
    have h := ih ((level_succ _ _ _).mp hx b hb)
    have h' : b • x = a • x - f 1 • x := by
      rw [show b = a - f 1 • (1 : A) from rfl, sub_smul, smul_assoc, one_smul]
    rw [h'] at h
    change contract H a.ofConv (reducedComul k x) ∈ P
    rw [contract_reduced, add_comm, ← sub_sub]
    exact (P).sub_mem h ((P).toSubmodule.smul_mem (a.ofConv x) (P).one_mem)

/-- The block of 1 is exactly the canonical copy of U(Prim H). -/
theorem identityBlock (k H : Type*) [Field k] [CharZero k] [Ring H] [HopfAlgebra k H]
    [IsCocomm k H] : weightSpace (1 : GroupLike k H) =
      (Bialgebra.primitiveEnvelopingMap k H).toAlgHom.range.toSubmodule := by
  rw [Bialgebra.primitiveEnvelopingMap_range]
  apply le_antisymm
  · intro x hx
    obtain ⟨n, hn⟩ := (mem_weightSpace_smul _ _).mp hx
    exact mem_primitiveAlgebra_of_level (n := n) hn
  · exact fun _ hx => weight_of_mem_primitiveAlgebra hx

end CatLib.Cartier
