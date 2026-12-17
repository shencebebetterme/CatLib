/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Flat.X5.Columns
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Flat.Crossing
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Flat.Trees

/-! # Incidences at vertex 4 and support of its crossings -/

@[expose] public section
namespace CatLib.MoritaClassification.Flat.X5
set_option maxRecDepth 6000
set_option maxHeartbeats 8000000

def layout : Layout N 4 AlgebraX5.slot where
  a := (0 : Fin 1)
  b := (0 : Fin 1)
  only := by decide +kernel
  back := by decide +kernel
  src := by change ∀ i : Fin 1, i = 0; decide
  ret := by change ∀ i : Fin 1, i = 0; decide
  paths := index
  zero := by decide +kernel
  via := slot_path

theorem support : N.Support := by
  unfold Network.Support
  intro x
  fin_cases x <;> decide +kernel

end CatLib.MoritaClassification.Flat.X5
