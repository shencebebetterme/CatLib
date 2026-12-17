/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Horizontal.Blocks
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Horizontal.Backward

/-! Horizontal table Backward, with a common bound on each direction. -/

@[expose] public section
namespace CatLib.MoritaClassification.Horizontal.Backward
open Flat
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def blocksD : Blocks d :=
  Blocks.onEdges D 24 denD (by decide) denD_eq
    (by decide +kernel)

def blocksE : Blocks d :=
  Blocks.onEdges (fun x y v z => E v z x y) 28 denE (by decide) (fun x y v z => denE_eq v z x y)
    (by decide +kernel)

def table : Table d := ⟨blocksD,blocksE⟩

theorem table_D {x y v z : Vertex} (xv : edge x v) (yz : edge y z) :
    (table.D.raw x y v z).val = (D x y v z).val :=
  by
    ext i j
    simp only [table,blocksD,Blocks.onEdges,ite_eq_left (show
      edge x v ∧ edge y z ∧ 0 < d x y ∧ 0 < d v z from
      ⟨xv,yz,Nat.zero_lt_of_lt i.isLt,Nat.zero_lt_of_lt j.isLt⟩)]

theorem table_E {x y v z : Vertex} (xv : edge x v) (yz : edge y z) :
    (table.E.raw v z x y).val = (E x y v z).val :=
  by
    ext i j
    simp only [table,blocksE,Blocks.onEdges,ite_eq_left (show
      edge v x ∧ edge z y ∧ 0 < d v z ∧ 0 < d x y from
      ⟨reverse _ _ xv,reverse _ _ yz,Nat.zero_lt_of_lt i.isLt,Nat.zero_lt_of_lt j.isLt⟩)]

end CatLib.MoritaClassification.Horizontal.Backward
