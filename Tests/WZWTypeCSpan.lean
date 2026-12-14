import CatLib.Modular.WZW.TypeCSpan

/-! # Interpolation probes at all dominant labels in type C -/

open CatLib CatLib.WZW CatLib.WZW.TypeC
noncomputable section
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)

example (r : ℕ) (hr : r ≤ n) :
    (fun b => elementary hn k b r) ∈ Submodule.span ℂ (Set.range (fun j : Fin (r+1) =>
      (DynkinType.C n hn).probeValue k (exterior hn hk j.val).integrableModule)) :=
  elementary_mem hn hk r hr

#print axioms DynkinType.orbitProbe_mem
#print axioms elementary_eq
#print axioms elementary_mem
