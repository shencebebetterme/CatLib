/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Flat.X5.Data
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Flat.Coordinates
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.AlgebraX5.Transport

/-! # Paths and normalized columns at vertex 4

The ordering groups paths by intermediate vertex. The second
edge varies fastest within each group.
-/

@[expose] public section
namespace CatLib.MoritaClassification.Flat.X5
open CatLib.Connection
open AlgebraX5 (Quad)
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000
set_option Elab.async false

local instance : NeZero (N.d 0 4) := ⟨by decide +kernel⟩
local instance : NeZero (N.d 4 0) := ⟨by decide +kernel⟩

abbrev Route := CatLib.Connection.Pair N.d N.d 4 4

def path (i : Fin 25) : Route :=
  if i.val < 1 then ⟨0,Fin.ofNat 1 ((i.val - 0) / 1),Fin.ofNat 1 (i.val - 0)⟩ else
  if i.val < 17 then ⟨1,Fin.ofNat 4 ((i.val - 1) / 4),Fin.ofNat 4 (i.val - 1)⟩ else
  if i.val < 18 then ⟨2,Fin.ofNat 1 ((i.val - 17) / 1),Fin.ofNat 1 (i.val - 17)⟩ else
  if i.val < 19 then ⟨3,Fin.ofNat 1 ((i.val - 18) / 1),Fin.ofNat 1 (i.val - 18)⟩ else
  if i.val < 23 then ⟨4,Fin.ofNat 2 ((i.val - 19) / 2),Fin.ofNat 2 (i.val - 19)⟩ else
  if i.val < 24 then ⟨5,Fin.ofNat 1 ((i.val - 23) / 1),Fin.ofNat 1 (i.val - 23)⟩ else
  ⟨6,Fin.ofNat 1 ((i.val - 24) / 1),Fin.ofNat 1 (i.val - 24)⟩

def number (p : Route) : Fin 25 :=
  let start := [0,1,17,18,19,23,24][p.1.val]?.getD 0
  Fin.ofNat 25 (start + p.2.1.val * N.d p.1 4 + p.2.2.val)

def index : Fin 25 ≃ Route where
  toFun := path
  invFun := number
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by
    have h : ∀ (k : Label) (a : Fin (N.d 4 k)) (b : Fin (N.d k 4)),
        let p := path (number ⟨k,a,b⟩)
        p.1 = k ∧ p.2.1.val = a.val ∧ p.2.2.val = b.val := by decide +kernel
    exact fun ⟨k,a,b⟩ => path_ext (h k a b)

theorem slot_path : ∀ i k, index (AlgebraX5.slot i k) = ⟨4,i,k⟩ := by
  decide +kernel

theorem cap_root : N.cap 0 (K 0) capDen 4 0 0 = 1 := by
  have e : (K 0 4).t 0 0 0 = Quad.scalar capDen := by decide +kernel
  rw [Network.cap,e,Quad.val_scalar]
  exact div_self (by exact_mod_cast (show capDen ≠ 0 by decide +kernel))

private theorem cap_table : ∀ j : Fin 25,
    Quad.scale (AlgebraX5.denominator) ((K 4 (path j).1).t 0 (path j).2.1 (path j).2.2) =
      Quad.scale capDen (AlgebraX5.Columns.column j).cap := by decide +kernel

theorem cap_entry (j : Fin 25) :
    N.cap 4 (K 4) capDen (index j).1 (index j).2.1 (index j).2.2 =
      AlgebraX5.Columns.coeff (AlgebraX5.Columns.column j).cap := by
  have eq := ratio (by decide +kernel) (by decide +kernel) (cap_table j)
  exact eq

private theorem roots0 : ∀ j : Fin 2,
    Quad.scale AlgebraX5.denominator ((T0 0 4 4).t 0 0 j) = Quad.scale den (AlgebraX5.Columns.unit 0 j) ∧
    Quad.scale AlgebraX5.denominator ((T0 4 0 4).t 0 j 0) = Quad.scale den (AlgebraX5.Columns.unit 0 j) := by
  decide +kernel

theorem root0 (j : Fin 2) :
    N.vertex 0 (T0 0) den 4 4 0 0 j = if (0 : Fin 2) = j then 1 else 0 := by
  rw [← AlgebraX5.Columns.unit_coeff]
  exact ratio (by decide +kernel) (by decide +kernel) (roots0 j).1

theorem scalar0 (j : Fin 2) :
    N.vertex 4 (T0 4) den 0 4 0 j 0 =
      AlgebraX5.Columns.coeff (AlgebraX5.Columns.unit 0 j) := by
  exact ratio (by decide +kernel) (by decide +kernel) (roots0 j).2

private theorem matrix0 : ∀ (j : Fin 25) (i : Fin 2),
    Quad.scale (AlgebraX5.denominator) ((T0 4 4 (path j).1).t i (path j).2.1 (path j).2.2) =
      Quad.scale den (AlgebraX5.Columns.entry j 0 i) := by
  decide +kernel

theorem entry0 (j : Fin 25) (i : Fin 2) :
    N.vertex 4 (T0 4) den 4 (index j).1 i (index j).2.1 (index j).2.2 =
      AlgebraX5.Columns.coeff (AlgebraX5.Columns.entry j 0 i) := by
  have eq := ratio (by decide +kernel) (by decide +kernel) (matrix0 j i)
  exact eq

private theorem roots1 : ∀ j : Fin 2,
    Quad.scale AlgebraX5.denominator ((T1 0 4 4).t 0 0 j) = Quad.scale den (AlgebraX5.Columns.unit 1 j) ∧
    Quad.scale AlgebraX5.denominator ((T1 4 0 4).t 0 j 0) = Quad.scale den (AlgebraX5.Columns.unit 1 j) := by
  decide +kernel

theorem root1 (j : Fin 2) :
    N.vertex 0 (T1 0) den 4 4 0 0 j = if (1 : Fin 2) = j then 1 else 0 := by
  rw [← AlgebraX5.Columns.unit_coeff]
  exact ratio (by decide +kernel) (by decide +kernel) (roots1 j).1

theorem scalar1 (j : Fin 2) :
    N.vertex 4 (T1 4) den 0 4 0 j 0 =
      AlgebraX5.Columns.coeff (AlgebraX5.Columns.unit 1 j) := by
  exact ratio (by decide +kernel) (by decide +kernel) (roots1 j).2

private theorem matrix1 : ∀ (j : Fin 25) (i : Fin 2),
    Quad.scale (AlgebraX5.denominator) ((T1 4 4 (path j).1).t i (path j).2.1 (path j).2.2) =
      Quad.scale den (AlgebraX5.Columns.entry j 1 i) := by
  decide +kernel

theorem entry1 (j : Fin 25) (i : Fin 2) :
    N.vertex 4 (T1 4) den 4 (index j).1 i (index j).2.1 (index j).2.2 =
      AlgebraX5.Columns.coeff (AlgebraX5.Columns.entry j 1 i) := by
  have eq := ratio (by decide +kernel) (by decide +kernel) (matrix1 j i)
  exact eq

end CatLib.MoritaClassification.Flat.X5
