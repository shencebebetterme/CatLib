/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:57:54 +08:00
-/
module

public import CatLib.HopfAlgebra.AssociatedGraded.Map
public import Mathlib.LinearAlgebra.Isomorphisms

/-! # Quotient layers of a split filtration -/

@[expose] public section
noncomputable section

namespace CatLib.SplitGrading
open DirectSum
variable {k V W U : Type*} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]
  (d : SplitGrading k V) (e : SplitGrading k W) (c : SplitGrading k U)

/-- Discarding the top homogeneous term lowers the filtration by one. -/
theorem sub_proj_mem {x : V} {n : ℕ} (hx : x ∈ d.stage (n+1)) :
    x - d.proj (n+1) x ∈ d.stage n := by
  rw [stage_succ, Submodule.mem_sup] at hx
  obtain ⟨u, hu, v, hv, rfl⟩ := hx
  rw [map_add, d.proj_of_lt hu (Nat.lt_succ_self n), zero_add, d.proj_same hv,
    add_sub_cancel_right]
  exact hu

theorem mem_stage_iff {x : V} {n : ℕ} :
    x ∈ d.stage n ↔ ∀ j > n, d.proj j x = 0 := by
  refine ⟨fun h _ hj => d.proj_of_lt h hj, fun h => ?_⟩
  obtain ⟨m, hm⟩ := d.exhaustive x
  induction m with
  | zero => exact d.stage_mono (Nat.zero_le _) hm
  | succ m ih =>
    by_cases h' : m+1 ≤ n
    · exact d.stage_mono h' hm
    have hs := d.sub_proj_mem hm
    rw [h _ (lt_of_not_ge h'), sub_zero] at hs
    exact ih hs

/-- Project the filtered piece to the complement of the previous stage. -/
def symbol (n : ℕ) : d.stage n →ₗ[k] d.part n :=
  ((d.proj n).codRestrict _ (d.proj_mem n)) ∘ₗ (d.stage n).subtype

theorem symbol_surjective (n : ℕ) : Function.Surjective (d.symbol n) :=
  fun x => ⟨⟨x.val, d.le_stage le_rfl x.property⟩, Subtype.ext (d.proj_same x.property)⟩

theorem ker_symbol (n : ℕ) :
    LinearMap.ker (d.symbol (n+1)) = (d.stage n).comap (d.stage (n+1)).subtype := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_comap]
  constructor
  · intro h
    have h' : d.proj (n+1) x.val = 0 := congrArg Subtype.val h
    have ht := d.sub_proj_mem x.property
    rw [h', sub_zero] at ht
    exact ht
  · intro h
    exact Subtype.ext (d.proj_of_lt h (Nat.lt_succ_self n))

/-- The degree-(n+1) summand is canonically the usual successive quotient
for the chosen splitting. -/
def quotientEquiv (n : ℕ) :
    (d.stage (n+1) ⧸ (d.stage n).comap (d.stage (n+1)).subtype) ≃ₗ[k] d.part (n+1) :=
  (Submodule.quotEquivOfEq _ _ (d.ker_symbol n).symm).trans
    ((d.symbol (n+1)).quotKerEquivOfSurjective (d.symbol_surjective _))

theorem quotientEquiv_mk (n : ℕ) (x : d.stage (n+1)) :
    d.quotientEquiv n (Submodule.Quotient.mk x) = d.symbol (n+1) x := rfl

/-- The associated graded map on quotient layers sends the symbol of x
to the symbol of its image. -/
theorem gr_symbol {f : V →ₗ[k] W} (h : d.Filtered e f) (n : ℕ) (x : d.stage n) :
    d.gr e f (d.symbol n x) = e.symbol n ⟨f x, h n _ x.property⟩ :=
  d.gr_proj e h x.property

end CatLib.SplitGrading
