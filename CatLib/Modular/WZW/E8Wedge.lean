/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:38:27 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeightChain
public import CatLib.Modular.WZW.E8Adjoint

/-! # Three E₈ fundamental weights from the adjoint chain

The first five positive roots in the adjoint graph have one-step
strings along the initial part of the reversed diagram. Wedges of
length three, four and five yield the fundamental weights numbered
five, four and three, respectively.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.E8Adjoint
open QuantumGroup QuantumGroup.Lusztig QuantumGroup.E8Vector MinusculeOrbit
set_option backward.isDefEq.respectTransparency false
variable (k : ℕ)
local notation "D" => DynkinType.E₈.quantumDatum k
local notation "B" => graph.basis D valid

def first (j : Fin 5) : Fin 248 := ⟨j.val, by omega⟩

private theorem degrees (p : Fin 5) (j : Fin 8) :
    label (first p) (Fin.revPerm j) =
      (if p.val = j.val then 1 else 0) - (if p.val = j.val+1 then 1 else 0) := by
  revert p j
  decide

private theorem short (s : Half) (i : Fin 8) (j : Fin 5) (n : ℕ)
    (hn : (if label (first j) i = source s then 1 else 0) < n) :
    (graph.representation D valid).ρ (dp D s i n) (B (first j)) = 0 := by
  rw [ShortGraph.dp_basis]
  match n with
  | 0 => omega
  | 1 =>
    have e : ∀ s i j, label (first j) i ≠ source s → arrow s i (first j) = none := by
      intro u; cases u <;> decide
    rw [ShortGraph.column, show graph.arrow s i (first j) = none from
      e s i j (by split_ifs at hn <;> omega), ShortGraph.vector]
  | 2 =>
    have e : ∀ s i j, graph.second s i (first j) = none := by intro u; cases u <;> decide
    rw [ShortGraph.column, e, ShortGraph.vector]
  | _ + 3 => rw [ShortGraph.column, ShortGraph.vector]

private theorem down (j : Fin 4) :
    arrow .neg (Fin.revPerm (⟨j.val,by omega⟩ : Fin 8)) (first j.castSucc) =
      some (first j.succ, 0) := by
  revert j
  decide

private theorem upStep (j : Fin 4) :
    arrow .pos (Fin.revPerm (⟨j.val,by omega⟩ : Fin 8)) (first j.succ) =
      some (first j.castSucc, 0) := by
  revert j
  decide

/-- The first `i + 1` adjoint basis vectors along the long arm. -/
def letters (i : Fin 8) (hi : i ≤ 4) (p : Fin (i.val+1)) : Fin 248 :=
  first ⟨p.val,by omega⟩

theorem chain (i : Fin 8) (hi : i ≤ 4) :
    (adjoint k).LetterChain Fin.revPerm i (letters i hi) where
  label p j := degrees ⟨p.val,by omega⟩ j
  short j s p := short k s j ⟨p.val,by omega⟩
  param _ _ := by
    change DynkinType.E₈.q k ^ (1 : ℕ) = DynkinType.E₈.q k
    rw [pow_one]
  lower j hj := by
    let l : Fin 4 := ⟨j.val,by omega⟩
    change (graph.representation D valid).ρ (dp D .neg (Fin.revPerm j) 1) (B (first l.castSucc)) =
      B (first l.succ)
    rw [ShortGraph.dp_basis, ShortGraph.column, show graph.arrow .neg (Fin.revPerm j)
      (first l.castSucc) = some (first l.succ,0) from down l, ShortGraph.vector, pow_zero, one_smul]
    rfl
  raise j hj := by
    let l : Fin 4 := ⟨j.val,by omega⟩
    change (graph.representation D valid).ρ (dp D .pos (Fin.revPerm j) 1) (B (first l.succ)) =
      B (first l.castSucc)
    rw [ShortGraph.dp_basis, ShortGraph.column, show graph.arrow .pos (Fin.revPerm j)
      (first l.succ) = some (first l.castSucc,0) from upStep l, ShortGraph.vector, pow_zero, one_smul]
    rfl

theorem realizable_five : Realizable D (Pi.single 5 1) := (chain k 2 (by decide)).realizable
theorem realizable_four : Realizable D (Pi.single 4 1) := (chain k 3 (by decide)).realizable
theorem realizable_three : Realizable D (Pi.single 3 1) := (chain k 4 (by decide)).realizable

end CatLib.WZW.E8Adjoint
