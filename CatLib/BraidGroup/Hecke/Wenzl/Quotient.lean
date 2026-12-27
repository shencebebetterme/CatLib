/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.BraidGroup.Hecke.Wenzl.Radical
public import CatLib.BraidGroup.Hecke.Wenzl.LabelsSimple
public import CatLib.OperatorAlgebra.TracialState
public import Mathlib.RingTheory.Congruence.Hom
public import Mathlib.Algebra.Star.StarAlgHom

@[expose] public section
/-! # The tower of reduced Hecke algebras

At level `n` the quotient by the trace radical is the product of matrix algebras
indexed by the alcove diagrams of size `n`. We use those diagrams directly as
block labels at every level, including level zero. The tower maps are injective
star homomorphisms preserving the faithful tracial states. -/

namespace CatLib.HeckeAlgebra.Wenzl

open scoped ComplexOrder Matrix
noncomputable section

/-- The matrix blocks of the reduced algebra. Here `k` bounds the number
of rows and `K` bounds the difference of the first and last rows. -/
abbrev Reduced (k K n : ℕ) [NeZero (k + K)] :=
  ∀ μ : Alc k (k+K) n, Matrix (Fin (Fintype.card (Fiber μ))) (Fin (Fintype.card (Fiber μ))) ℂ

variable {k K m n r : ℕ} [NeZero (k+K)] (hl : 3 ≤ k+K) (hk : 2 ≤ k) (hK : 0 < K)
local notation "H" => HeckeAlgebra ℂ (root (k+K)-1) (root (k+K))

/-- The joint block map respects adjoints. -/
theorem blockHom_conjStar (x : H n) :
    blockHom hl n (conjStar hl n x) = star (blockHom (k := k) (K := K) hl n x) := by
  funext μ
  have hb : blockRep hl μ (conjStar hl n x) = (blockRep hl μ x)ᴴ := by
    ext g f
    rw [blockRep_apply, rep_starAnti]
    rfl
  change finRep hl μ _ = star (finRep hl μ x)
  rw [finRep, AlgHom.comp_apply, hb]
  rfl

include hk in
theorem blockHom_eq_zero_iff_mem (x : H n) :
    blockHom (k := k) (K := K) hl n x = 0 ↔ x ∈ radical hl k n :=
  (blockHom_eq_zero_iff hl hk x).trans (TwoSidedIdeal.mem_ker _).symm

include hk hK in
/-- The quotient ring by the trace radical is semisimple. -/
theorem isSemisimpleRing_quotient (n : ℕ) :
    IsSemisimpleRing (radical hl k n).ringCon.Quotient := by
  let φ := blockHom (k := k) (K := K) hl n
  have h : radical hl k n = TwoSidedIdeal.ofRingCon (RingCon.ker φ.toRingHom) := by
    ext x
    change x ∈ radical hl k n ↔ φ x = φ 0
    rw [map_zero, blockHom_eq_zero_iff_mem hl hk]
  rw [h]
  exact (RingCon.quotientKerEquivOfSurjective φ.toRingHom
    (blockHom_surjective hl hk hK)).symm.isSemisimpleRing

include hk hK in
theorem blockHom_incl_eq_zero_iff (hmn : m ≤ n) (x : H m) :
    blockHom (k := k) (K := K) hl n (incl _ _ hmn x) = 0 ↔ blockHom hl m x = 0 := by
  rw [blockHom_eq_zero_iff_mem hl hk, blockHom_eq_zero_iff_mem hl hk,
    incl_mem_radical_iff hl (by omega) (by omega)]

/-- The tower maps induced by adding strands. -/
def reducedIncl (hmn : m ≤ n) : Reduced k K m →⋆ₐ[ℂ] Reduced k K n :=
  let f := (blockHom (k := k) (K := K) hl n).comp (incl _ _ hmn)
  let φ := AlgHom.descend (blockHom_surjective hl hk hK) f
    (fun x => (blockHom_incl_eq_zero_iff hl hk hK hmn x).2)
  have hφ : ∀ x : H m, φ (blockHom hl m x) = blockHom hl n (incl _ _ hmn x) :=
    fun x => AlgHom.descend_apply _ _ _ x
  { φ with
    map_star' := by
      intro a
      obtain ⟨x, rfl⟩ := blockHom_surjective hl hk hK a
      change φ (star (blockHom hl m x)) = star (φ _)
      rw [← blockHom_conjStar, hφ, hφ, ← blockHom_conjStar, conjStar, conjStar, starAnti_incl] }

@[simp] theorem reducedIncl_blockHom (hmn : m ≤ n) (x : H m) :
    reducedIncl hl hk hK hmn (blockHom hl m x) = blockHom hl n (incl _ _ hmn x) :=
  AlgHom.descend_apply (blockHom_surjective hl hk hK)
    ((blockHom (k := k) (K := K) hl n).comp (incl _ _ hmn))
    (fun x => (blockHom_incl_eq_zero_iff hl hk hK hmn x).2) x

theorem reducedIncl_injective (hmn : m ≤ n) :
    Function.Injective (reducedIncl hl hk hK hmn) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  obtain ⟨x, rfl⟩ := blockHom_surjective hl hk hK a
  rwa [reducedIncl_blockHom, blockHom_incl_eq_zero_iff hl hk hK] at ha

@[simp] theorem reducedIncl_refl (a : Reduced k K n) : reducedIncl hl hk hK le_rfl a = a := by
  obtain ⟨x, rfl⟩ := blockHom_surjective hl hk hK a
  rw [reducedIncl_blockHom, incl_refl_apply]

theorem reducedIncl_trans (hmn : m ≤ n) (hnr : n ≤ r) (a : Reduced k K m) :
    reducedIncl hl hk hK hnr (reducedIncl hl hk hK hmn a) =
      reducedIncl hl hk hK (hmn.trans hnr) a := by
  obtain ⟨x, rfl⟩ := blockHom_surjective hl hk hK a
  rw [reducedIncl_blockHom, reducedIncl_blockHom, reducedIncl_blockHom, incl_incl]

include hk hK in
theorem ker_blockHom_le_ker_pathTrace (n : ℕ) :
    LinearMap.ker (blockHom (k := k) (K := K) hl n).toLinearMap ≤
      LinearMap.ker (pathTrace hl k n) := by
  intro x hx
  have h := (trace_mul_eq_zero_iff hl (by omega : 1 ≤ k) (by omega) x).2
    ((blockHom_eq_zero_iff hl hk x).1 hx) 1
  rwa [mul_one] at h

/-- The Markov trace descends to the reduced algebras. -/
def reducedTrace (n : ℕ) : Reduced k K n →ₗ[ℂ] ℂ :=
  (blockHom (k := k) (K := K) hl n).toLinearMap.liftOfSurjective (blockHom_surjective hl hk hK)
    ⟨_, ker_blockHom_le_ker_pathTrace hl hk hK n⟩

@[simp] theorem reducedTrace_blockHom (x : H n) :
    reducedTrace hl hk hK n (blockHom hl n x) = pathTrace hl k n x :=
  LinearMap.equivOfSurjective_apply (f := (blockHom (k := k) (K := K) hl n).toLinearMap)
    (blockHom_surjective hl hk hK) (ker_blockHom_le_ker_pathTrace hl hk hK n)

theorem reducedTrace_reducedIncl (hmn : m ≤ n) (a : Reduced k K m) :
    reducedTrace hl hk hK n (reducedIncl hl hk hK hmn a) = reducedTrace hl hk hK m a := by
  obtain ⟨x, rfl⟩ := blockHom_surjective hl hk hK a
  rw [reducedIncl_blockHom, reducedTrace_blockHom, reducedTrace_blockHom,
    ← limitTrace_apply hl (by omega : 1 ≤ k) (by omega), toLimit_incl, limitTrace_apply]

theorem reducedTrace_faithful (n : ℕ) :
    (reducedTrace hl hk hK n).IsFaithfulTracialState := by
  have hk' : 1 ≤ k := by omega
  have hkl : k < k + K := by omega
  refine ⟨?_, fun a b => ?_, fun a => ?_, fun a ha => ?_⟩
  · rw [← map_one (blockHom hl n), reducedTrace_blockHom, trace_one hl hk' hkl]
  · obtain ⟨x, rfl⟩ := blockHom_surjective hl hk hK a
    obtain ⟨y, rfl⟩ := blockHom_surjective hl hk hK b
    rw [← map_mul, ← map_mul, reducedTrace_blockHom, reducedTrace_blockHom,
      trace_comm hl hk' hkl]
  · obtain ⟨x, rfl⟩ := blockHom_surjective hl hk hK a
    rw [← blockHom_conjStar, reducedTrace_blockHom, reducedTrace_blockHom,
      trace_conjStar hl hk' hkl]
  · obtain ⟨x, rfl⟩ := blockHom_surjective hl hk hK a
    rw [← blockHom_conjStar, ← map_mul, reducedTrace_blockHom]
    exact lt_of_le_of_ne (trace_starAnti_mul_self_nonneg hl hk' hkl x)
      fun e => ha ((blockHom_eq_zero_iff hl hk x).2
        ((trace_starAnti_mul_self_eq_zero_iff hl hk' hkl x).1 e.symm))

end

end CatLib.HeckeAlgebra.Wenzl
