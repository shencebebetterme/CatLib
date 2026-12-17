/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:26:41 +08:00
-/
module

public import CatLib.Modular.WZW.TypeCSpan
public import CatLib.Modular.WZW.TypeCTriangular
public import CatLib.Modular.WZW.TypeCInterpolation
public import CatLib.Modular.WZW.TypeCKernelSpan
public import CatLib.Modular.WZW.ColumnCharacter

/-! # The type C fundamental characters

Reciprocity with earlier fundamental labels tests every coefficient
below the leading weight. Parity excludes the immediately preceding
label, so the available elementary coefficients form a separating family.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeC
open DynkinType Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
local notation "T" => C n hn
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
    exact character_of_column (E) ((E) r) hr (Nat.sub_le r 1)
      (l := r) (by omega) (exterior_triangular hn hk r hr) (fun m b => elementary hn k b m)
      (fun m hm => elementary_probe hn hk m (by omega)
        (fun s hs => ih s (by omega) (by omega))) (fun _ _ => rfl)
      (fun R hR _ => elementary_independent hn hk r R hR)

include hk in
theorem kernel_probe (z : ℂ) : (fun b => kernel hn k b z) ∈ (T).probeSpace k := by
  refine (Submodule.span_le.mpr ?_ : Submodule.span ℂ (Set.range (fun m : J =>
    fun b => elementary hn k b m.val)) ≤ (T).probeSpace k) (kernel_mem hn k z)
  rintro _ ⟨i,rfl⟩
  have hi := Nat.le_of_lt_succ i.isLt
  exact elementary_probe hn hk _ hi (fun s hs => exterior_character hn hk s (hs.trans hi))

end CatLib.WZW.TypeC
