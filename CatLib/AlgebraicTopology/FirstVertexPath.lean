/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.AlgebraicTopology.DoldKan.Equivalence
public import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence

@[expose] public section
/-! # Paths starting at zero in a simplicial object -/

universe v u

open CategoryTheory Limits Simplicial Opposite

noncomputable section

namespace SimplexCategory

/-- The map that fixes a new first vertex. -/
def consVertexMap {m n : SimplexCategory} (θ : m ⟶ n) : ⦋m.len + 1⦌ ⟶ ⦋n.len + 1⦌ :=
  Hom.mk ⟨Fin.cases 0 fun j => (θ.toOrderHom j).succ, fun a b h => by
    induction a using Fin.cases with
    | zero => simp
    | succ a =>
      induction b using Fin.cases with
      | zero => simp at h
      | succ b => simpa using θ.toOrderHom.monotone (by simpa using h)⟩

/-- Adjoining a first vertex. -/
def consVertex : SimplexCategory ⥤ SimplexCategory where
  obj n := ⦋n.len + 1⦌
  map := consVertexMap
  map_id _ := Hom.ext _ _ (OrderHom.ext _ _ (funext (Fin.cases rfl fun _ => rfl)))
  map_comp _ _ := Hom.ext _ _ (OrderHom.ext _ _ (funext (Fin.cases rfl fun _ => rfl)))

/-- The inclusion of the old vertices. -/
def consVertexIncl : 𝟭 SimplexCategory ⟶ consVertex where
  app n := δ (n := n.len) 0
  naturality _ _ _ := Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))

/-- The first vertex. -/
def consVertexPoint : (Functor.const SimplexCategory).obj ⦋0⦌ ⟶ consVertex where
  app n := const ⦋0⦌ ⦋n.len + 1⦌ 0
  naturality _ _ _ := Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))

end SimplexCategory

namespace SimplexCategory

/-- Adjoining a new first vertex shifts the coface index. -/
theorem consVertexMap_δ {k : ℕ} (i : Fin (k + 2)) :
    consVertexMap (SimplexCategory.δ i) = SimplexCategory.δ i.succ := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))
  induction j using Fin.cases with
  | zero => exact (Fin.succ_succAbove_zero i).symm
  | succ j => exact (Fin.succ_succAbove_succ i j).symm

end SimplexCategory
