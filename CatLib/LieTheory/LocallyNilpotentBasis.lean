/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 17:54:26 +08:00
-/
module

public import CatLib.LieTheory.EnvelopingAlgebra.FilteredPBW
public import Mathlib.Algebra.Lie.OfAssociative

/-! # Finite generation for modules with a locally nilpotent basis action -/

@[expose] public section
namespace CatLib.LieTheory
open LieModule Module UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

private theorem finite_powers (T : End K M) (v : M) (h : ∃ n : ℕ, (T ^ n) v = 0) :
    (Set.range fun n : ℕ => (T ^ n) v).Finite := by
  obtain ⟨b, hb⟩ := h
  refine ((Set.finite_Iic b).image fun n => (T ^ n) v).subset ?_
  rintro _ ⟨n, rfl⟩
  rcases le_total n b with hn | hn
  · exact ⟨n, hn, rfl⟩
  · refine ⟨b, Set.mem_Iic.mpr le_rfl, ?_⟩
    change (T ^ b) v = (T ^ n) v
    conv_rhs => rw [← Nat.sub_add_cancel hn, pow_add, End.mul_apply, hb, map_zero]
    exact hb

/-- With a fixed order on finitely many locally nilpotent operators,
varying all exponents gives only finitely many values on a fixed vector.
The nilpotence bound for an operator may depend on the entire suffix. -/
theorem finite_orderedPowers {n : ℕ} (T : Fin n → End K M)
    (nil : ∀ i v, ∃ d : ℕ, (T i ^ d) v = 0) (v : M) :
    (Set.range fun a : Fin n → ℕ => (List.ofFn fun i => T i ^ a i).prod v).Finite := by
  induction n with
  | zero => simp
  | succ n ih =>
    have tail := ih (fun i => T i.succ) (fun i => nil i.succ)
    refine (tail.biUnion (t := fun w => Set.range fun d : ℕ => (T 0 ^ d) w)
      (fun w _ => finite_powers _ w (nil 0 w))).subset ?_
    rintro _ ⟨a, rfl⟩
    simp only [List.ofFn_succ, List.prod_cons, End.mul_apply]
    exact Set.mem_biUnion ⟨fun i => a i.succ, rfl⟩ ⟨a 0, rfl⟩

/-- The vector-space basis case of BK 7.3.7. A finite set `s` of module
generators suffices if every basis element of the Lie algebra acts locally
nilpotently. PBW orders products without any commutativity hypothesis.
The book allows a generating set for the Lie bracket alone. -/
theorem finiteDimensional_of_locallyNilpotent_basis
    {L : Type*} [LieRing L] [LieAlgebra K L] [LieRingModule L M] [LieModule K L M]
    {n : ℕ} (b : Basis (Fin n) K L)
    (nil : ∀ i v, ∃ d : ℕ, (toEnd K L M (b i) ^ d) v = 0)
    (s : Set M) (hs : s.Finite) (gen : LieSubmodule.lieSpan K L s = ⊤) :
    Module.Finite K M := by
  let ρ := lift K (toEnd K L M)
  let T := fun i => toEnd K L M (b i)
  let orbit := fun v : M => Set.range fun a : Fin n → ℕ =>
    (List.ofFn fun i => T i ^ a i).prod v
  let P := Submodule.span K (⋃ v ∈ s, orbit v)
  let N : LieSubmodule K L M :=
    { carrier := {v | ∀ u, ρ u v ∈ P}
      zero_mem' := fun u => by rw [map_zero]; exact P.zero_mem
      add_mem' := fun {v w} hv hw u => by rw [map_add]; exact P.add_mem (hv u) (hw u)
      smul_mem' := fun c v hv u => by rw [map_smul]; exact P.smul_mem c (hv u)
      lie_mem := by
        intro x v hv u
        have h := hv (u * ι K x)
        rw [map_mul, End.mul_apply, show ρ (ι K x) = toEnd K L M x from lift_ι_apply _ _ _] at h
        exact h }
  have hN : LieSubmodule.lieSpan K L s ≤ N := by
    apply LieSubmodule.lieSpan_le.mpr
    intro v hv u
    have hu : u ∈ Submodule.span K (Set.range (envelopingBasis b)) := by
      rw [Basis.span_eq]
      exact Submodule.mem_top
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      apply Submodule.subset_span
      apply Set.mem_biUnion hv
      refine ⟨a, ?_⟩
      simp only [envelopingBasis_apply, envelopingMonomial, map_list_prod, List.map_ofFn,
        Function.comp_def, map_pow, ρ, lift_ι_apply, T]
    | zero => simp
    | add x y _ _ hx hy => simpa using P.add_mem hx hy
    | smul c x _ hx => simpa using P.smul_mem c hx
  rw [gen, top_le_iff] at hN
  have full : P = ⊤ := by
    apply top_unique
    intro v _
    have hv : v ∈ N := by rw [hN]; exact LieSubmodule.mem_top _
    simpa using (show ρ 1 v ∈ P from hv 1)
  apply Module.Finite.of_fg_top
  rw [← full]
  exact Submodule.fg_span (hs.biUnion fun v _ => finite_orderedPowers T nil v)

end CatLib.LieTheory
