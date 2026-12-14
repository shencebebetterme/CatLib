module

public import CatLib.Modular.WZW.TypeCSpan
public import CatLib.Modular.WZW.TypeCTriangular
public import CatLib.Modular.WZW.TypeCInterpolation
public import CatLib.Modular.WZW.TypeCKernelSpan
public import CatLib.Modular.WZW.CharacterReciprocity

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
    obtain ⟨c,he⟩ := exterior_triangular hn hk r hr
    apply Weight.hasAlcoveCharacter_of_actualCharacter
    intro b
    rw [he]
    refine add_eq_left.mpr (sum_eq_zero fun i _ => ?_)
    have hir := i.isLt
    have hpos : 0 < r := by omega
    let h := (T).longestAction k
    let top : J := ⟨r,by omega⟩
    let inc : Fin (r-1) ↪ J := ⟨fun j => ⟨j.val, by omega⟩,
      fun _ _ e => Fin.ext (congrArg (fun s : J => s.val) e)⟩
    let R := insert top (univ.map inc)
    have hn' : top ∉ univ.map inc := by
      rintro hx
      obtain ⟨j,_,hj⟩ := mem_map.mp hx
      have e : j.val = r := congrArg Fin.val hj
      omega
    have hR : R.card ≤ r := by
      rw [card_insert_of_notMem hn', card_map, card_univ, Fintype.card_fin]
      omega
    let g (s : J) := if hs : s.val < r-1 then c ⟨s.val,hs⟩ * (((E) s.val).qdim : ℂ)
      else (((E) r).qdim : ℂ) - h.dimension ((E) r)
    have gi (j : Fin (r-1)) : g (inc j) = c j * (((E) j.val).qdim : ℂ) := by
      dsimp only [g,inc,Function.Embedding.coeFn_mk]
      rw [dite_eq_left j.isLt]
    have gt : g top = (((E) r).qdim : ℂ) - h.dimension ((E) r) := by
      unfold g
      rw [dite_eq_right (show ¬ top.val < r-1 by dsimp [top]; omega)]
    have test (d : ℕ) (hd : d < r) :
        ∑ j ∈ R, g j * elementary hn k ((E) j.val).val d = 0 := by
      have hg := elementary_probe hn hk d (by omega) (fun s hs =>
        ih s (by omega) (by omega))
      rw [sum_insert hn', sum_map, gt]
      simp_rw [gi]
      exact character_reciprocity h ((E) r) (fun j : Fin (r-1) => (E) j.val) c he hg
    have hi := elementary_independent hn hk r R hR g test (inc i)
      (mem_insert_of_mem (mem_map.mpr ⟨i,mem_univ _,rfl⟩))
    rw [gi] at hi
    have ci := (mul_eq_zero.mp hi).resolve_right
      (Complex.ofReal_ne_zero.mpr ((E) i.val).qdim_pos.ne')
    rw [ci, zero_mul]

include hk in
theorem kernel_probe (z : ℂ) : (fun b => kernel hn k b z) ∈ (T).probeSpace k := by
  refine (Submodule.span_le.mpr ?_ : Submodule.span ℂ (Set.range (fun m : J =>
    fun b => elementary hn k b m.val)) ≤ (T).probeSpace k) (kernel_mem hn k z)
  rintro _ ⟨i,rfl⟩
  have hi := Nat.le_of_lt_succ i.isLt
  exact elementary_probe hn hk _ hi (fun s hs => exterior_character hn hk s (hs.trans hi))

end CatLib.WZW.TypeC
