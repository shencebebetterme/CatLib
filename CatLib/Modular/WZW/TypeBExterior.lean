/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:57:11 +08:00
-/
module

public import CatLib.Modular.WZW.TypeBSpan
public import CatLib.Modular.WZW.TypeBTriangular
public import CatLib.Modular.WZW.TypeBSpinInterpolation
public import CatLib.Modular.WZW.TypeBKernelSpan
public import CatLib.Modular.WZW.ColumnCharacter

/-! # The type B fundamental characters

The spin character supplies the last interpolation equation, including
at level two where it vanishes at every nontrivial exterior column.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open DynkinType Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
local notation "T" => B n hn
local notation "E" => exterior hn hk
local notation "J" => Fin (n+1)

theorem elementary_probe (d : ℕ) (hd : d ≤ n)
    (hh : ∀ s ≤ d, ((E) s).HasAlcoveCharacter) :
    (fun b => elementary hn k b d) ∈ (T).probeSpace k := by
  refine (Submodule.span_le.mpr ?_ : Submodule.span ℂ (Set.range (fun j : Fin (d+1) =>
    (T).probeValue k ((E) j.val).integrableModule)) ≤ (T).probeSpace k)
    (elementary_mem hn hk d hd)
  rintro _ ⟨j,rfl⟩
  exact mem_probeSpace _ (hh j.val (Nat.le_of_lt_succ j.isLt))

theorem exterior_character (r : ℕ) (hr : r ≤ n) : ((E) r).HasAlcoveCharacter := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have hk' : 1 ≤ k := by omega
    let p (m : ℕ) : (Fin n → ℕ) → ℂ := if m = r then
      (T).probeValue k (spin hn hk').integrableModule else fun b => elementary hn k b m
    refine character_of_column (E) ((E) r) hr le_rfl
      (l := r+1) (by omega) (exterior_triangular hn hk r hr) p ?_ (fun _ _ => rfl) ?_
    · intro m hm
      dsimp only [p]
      split
      · exact mem_probeSpace _ ((spin hn hk').hasAlcoveCharacter_of_minuscule
          (spin_minuscule hn hk'))
      exact elementary_probe hn hk m (by omega) (fun s hs => ih s (by omega) (by omega))
    · intro R hR h0 f he
      refine elementary_spin_independent hn hk r R hR h0 f ?_ ?_
      · intro m hm
        simpa only [p,ite_eq_right hm.ne] using he m (by omega)
      simpa only [p,ite_true] using he r (by omega)

include hk in
theorem kernel_probe (z : ℂ) : (fun b => kernel hn k b z) ∈ (T).probeSpace k := by
  refine (Submodule.span_le.mpr ?_ : Submodule.span ℂ (Set.range (fun m : J =>
    fun b => elementary hn k b m.val)) ≤ (T).probeSpace k) (kernel_mem hn k z)
  rintro _ ⟨i,rfl⟩
  have hi := Nat.le_of_lt_succ i.isLt
  exact elementary_probe hn hk _ hi (fun s hs => exterior_character hn hk s (hs.trans hi))

include hk in
theorem fundamental_characters (i : Fin n) :
    ∃ c : Weight (T) k, c.val = Pi.single i 1 ∧ c.HasAlcoveCharacter := by
  by_cases ht : i.val+1 < n
  · refine ⟨(E) (i.val+1), ?_, exterior_character hn hk _ i.isLt⟩
    ext j
    simp only [exterior,exteriorLabel,Pi.single_apply,Fin.ext_iff,rank]
    split_ifs <;> omega
  have e : spinNode hn = i := Fin.ext (by have := spinNode_last hn; omega)
  have hk' : 1 ≤ k := by omega
  refine ⟨spin hn hk', ?_, (spin hn hk').hasAlcoveCharacter_of_minuscule
    (spin_minuscule hn hk')⟩
  simp only [spin,e]

end CatLib.WZW.TypeB
