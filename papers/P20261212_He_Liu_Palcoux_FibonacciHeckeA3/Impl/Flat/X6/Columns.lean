/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Flat.X6.Data
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Flat.Coordinates
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.AlgebraX6.Transport

/-! # Paths and normalized columns at vertex 1

The ordering groups paths by intermediate vertex. The second
edge varies fastest within each group.
-/

@[expose] public section
namespace CatLib.MoritaClassification.Flat.X6
open CatLib.Connection
open AlgebraX5 (Quad)
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000
set_option Elab.async false

local instance : NeZero (N.d 0 1) := ⟨by decide +kernel⟩
local instance : NeZero (N.d 1 0) := ⟨by decide +kernel⟩

abbrev Route := CatLib.Connection.Pair N.d N.d 1 1

def path (i : Fin 525) : Route :=
  if i.val < 1 then ⟨0,Fin.ofNat 1 ((i.val - 0) / 1),Fin.ofNat 1 (i.val - 0)⟩ else
  if i.val < 362 then ⟨1,Fin.ofNat 19 ((i.val - 1) / 19),Fin.ofNat 19 (i.val - 1)⟩ else
  if i.val < 378 then ⟨2,Fin.ofNat 4 ((i.val - 362) / 4),Fin.ofNat 4 (i.val - 362)⟩ else
  if i.val < 394 then ⟨3,Fin.ofNat 4 ((i.val - 378) / 4),Fin.ofNat 4 (i.val - 378)⟩ else
  if i.val < 475 then ⟨4,Fin.ofNat 9 ((i.val - 394) / 9),Fin.ofNat 9 (i.val - 394)⟩ else
  if i.val < 500 then ⟨5,Fin.ofNat 5 ((i.val - 475) / 5),Fin.ofNat 5 (i.val - 475)⟩ else
  ⟨6,Fin.ofNat 5 ((i.val - 500) / 5),Fin.ofNat 5 (i.val - 500)⟩

def number (p : Route) : Fin 525 :=
  let start := [0,1,362,378,394,475,500][p.1.val]?.getD 0
  Fin.ofNat 525 (start + p.2.1.val * N.d p.1 1 + p.2.2.val)

def index : Fin 525 ≃ Route where
  toFun := path
  invFun := number
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by
    have h : ∀ (k : Label) (a : Fin (N.d 1 k)) (b : Fin (N.d k 1)),
        let p := path (number ⟨k,a,b⟩)
        p.1 = k ∧ p.2.1.val = a.val ∧ p.2.2.val = b.val := by decide +kernel
    exact fun ⟨k,a,b⟩ => path_ext (h k a b)

theorem slot_path : ∀ i k, index (AlgebraX6.slot i k) = ⟨1,i,k⟩ := by
  decide +kernel

theorem cap_root : N.cap 0 (K 0) capDen 1 0 0 = 1 := by
  have e : (K 0 1).t 0 0 0 = Quad.scalar capDen := by decide +kernel
  rw [Network.cap,e,Quad.val_scalar]
  exact div_self (by exact_mod_cast (show capDen ≠ 0 by decide +kernel))

private theorem cap_table : ∀ j : Fin 525,
    Quad.scale (AlgebraX6.den ^ 2) ((K 1 (path j).1).t 0 (path j).2.1 (path j).2.2) =
      Quad.scale capDen (AlgebraX6.remote j).cap := by decide +kernel

theorem cap_entry (j : Fin 525) :
    N.cap 1 (K 1) capDen (index j).1 (index j).2.1 (index j).2.2 =
      AlgebraX6.transportedCap j := by
  have eq := ratio (by decide +kernel) (by decide +kernel) (cap_table j)
  rw [Nat.cast_pow] at eq
  exact eq

private theorem roots0 : ∀ j : Fin 19,
    Quad.scale AlgebraX6.den ((T0 0 1 1).t 0 0 j) = Quad.scale den (AlgebraX6.root j).b ∧
    Quad.scale AlgebraX6.den ((T0 1 0 1).t 0 j 0) = Quad.scale den (AlgebraX6.root j).b := by
  decide +kernel

theorem root0 (j : Fin 19) :
    N.vertex 0 (T0 0) den 1 1 0 0 j = AlgebraX6.b j := by
  exact ratio (by decide +kernel) (by decide +kernel) (roots0 j).1

theorem scalar0 (j : Fin 19) :
    N.vertex 1 (T0 1) den 0 1 0 j 0 =
      (AlgebraX6.unitRemote j).b.val / AlgebraX6.den := by
  rw [← AlgebraX6.unit_rows]
  exact ratio (by decide +kernel) (by decide +kernel) (roots0 j).2

private theorem matrix0 : ∀ (j : Fin 525) (i : Fin 19),
    Quad.scale (AlgebraX6.den * AlgebraX6.Columns.factor) ((T0 1 1 (path j).1).t i (path j).2.1 (path j).2.2) =
      Quad.scale den ((AlgebraX6.Columns.column j).B.entry i) := by
  decide +kernel

theorem entry0 (j : Fin 525) (i : Fin 19) :
    N.vertex 1 (T0 1) den 1 (index j).1 i (index j).2.1 (index j).2.2 =
      (AlgebraX6.Columns.column j).B.coeff i := by
  have eq := ratio (by decide +kernel) (by decide +kernel) (matrix0 j i)
  rw [Nat.cast_mul] at eq
  exact eq

private theorem roots1 : ∀ j : Fin 19,
    Quad.scale AlgebraX6.den ((T1 0 1 1).t 0 0 j) = Quad.scale den (AlgebraX6.root j).a ∧
    Quad.scale AlgebraX6.den ((T1 1 0 1).t 0 j 0) = Quad.scale den (AlgebraX6.root j).a := by
  decide +kernel

theorem root1 (j : Fin 19) :
    N.vertex 0 (T1 0) den 1 1 0 0 j = AlgebraX6.a j := by
  exact ratio (by decide +kernel) (by decide +kernel) (roots1 j).1

theorem scalar1 (j : Fin 19) :
    N.vertex 1 (T1 1) den 0 1 0 j 0 =
      (AlgebraX6.unitRemote j).a.val / AlgebraX6.den := by
  rw [← AlgebraX6.unit_rows]
  exact ratio (by decide +kernel) (by decide +kernel) (roots1 j).2

private theorem matrix1 : ∀ (j : Fin 525) (i : Fin 19),
    Quad.scale (AlgebraX6.den * AlgebraX6.Columns.factor) ((T1 1 1 (path j).1).t i (path j).2.1 (path j).2.2) =
      Quad.scale den ((AlgebraX6.Columns.column j).H.entry i) := by
  decide +kernel

theorem entry1 (j : Fin 525) (i : Fin 19) :
    N.vertex 1 (T1 1) den 1 (index j).1 i (index j).2.1 (index j).2.2 =
      (AlgebraX6.Columns.column j).H.coeff i := by
  have eq := ratio (by decide +kernel) (by decide +kernel) (matrix1 j i)
  rw [Nat.cast_mul] at eq
  exact eq

end CatLib.MoritaClassification.Flat.X6
