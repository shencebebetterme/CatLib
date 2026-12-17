/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:43:46 +08:00
-/
module

public import CatLib.Modular.WZW.ColumnCharacter
public import CatLib.Modular.WZW.TypeDSpan
public import CatLib.Modular.WZW.TypeDTriangular
public import CatLib.Modular.WZW.TypeDInterpolation
public import CatLib.Modular.WZW.TypeDKernelSpan

/-! # Fundamental probes of the even orthogonal series

The two top exterior labels have opposite signs in their last coordinate
and the same reciprocal elementary values. This allows the same
interpolation argument for both, with the earlier columns as probes.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeD
open DynkinType Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k)
local notation "T" => D n hn
local notation "E" => exterior hn hk
local notation "K" => column hn hk

theorem elementary_probe (d : ℕ) (hd : d ≤ n)
    (hh : ∀ r ≤ d, ∀ s, ((K) r s).HasAlcoveCharacter) :
    (fun b => elementary hn k b d) ∈ (T).probeSpace k := by
  refine (Submodule.span_le.mpr ?_ : Submodule.span ℂ (Set.range (fun j : Fin (d+1) × Bool =>
    (T).probeValue k ((K) j.1.val j.2).integrableModule)) ≤ (T).probeSpace k)
    (elementary_mem hn hk d hd)
  rintro _ ⟨j,rfl⟩
  exact mem_probeSpace _ (hh j.1.val (Nat.le_of_lt_succ j.1.isLt) j.2)

theorem column_character (r : ℕ) (hr : r ≤ n) (s : Bool) : ((K) r s).HasAlcoveCharacter := by
  induction r using Nat.strong_induction_on generalizing s with
  | h r ih =>
    refine character_of_column (E) ((K) r s) hr (Nat.sub_le r 1)
      (l := r) (by omega) (column_triangular hn hk r hr s) (fun m b => elementary hn k b m)
      (fun m hm => elementary_probe hn hk m (by omega)
        (fun i hi u => ih i (by omega) (by omega) u)) ?_ (fun R hR _ => elementary_independent hn hk r R hR)
    intro m _
    by_cases he : r = n ∧ s = false
    · obtain ⟨rfl,rfl⟩ := he
      rw [column_opposite,elementary_opposite]
    rw [column,ite_eq_right he]

include hk in
theorem kernel_probe (z : ℂ) : (fun b => kernel hn k b z) ∈ (T).probeSpace k := by
  refine (Submodule.span_le.mpr ?_ : Submodule.span ℂ (Set.range (fun m : Fin (n+1) =>
    fun b => elementary hn k b m.val)) ≤ (T).probeSpace k) (kernel_mem hn k z)
  rintro _ ⟨i,rfl⟩
  have hi := Nat.le_of_lt_succ i.isLt
  exact elementary_probe hn hk _ hi (fun r hr => column_character hn hk r (hr.trans hi))

include hk in
theorem fundamental_characters (i : Fin n) :
    ∃ c : Weight (T) k, c.val = Pi.single i 1 ∧ c.HasAlcoveCharacter := by
  by_cases ht : i.val+2 < n
  · refine ⟨(E) (i.val+1), ?_, ?_⟩
    · ext j
      simp only [exterior,exteriorLabel,Pi.single_apply,Fin.ext_iff,rank]
      split_ifs <;> omega
    simpa only [column_true] using column_character hn hk (i.val+1) i.isLt true
  let s := decide (i.val+1 = n)
  have e : spinNode hn s = i := by
    apply Fin.ext
    simp only [spinNode,s,decide_eq_true_eq]
    split <;> omega
  let hk' : 1 ≤ k := by omega
  refine ⟨spin hn hk' s, ?_,
    (spin hn hk' s).hasAlcoveCharacter_of_minuscule (spin_minuscule hn hk' s)⟩
  simp only [spin,e]

end CatLib.WZW.TypeD
