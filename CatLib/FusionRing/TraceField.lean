/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:28:12 +08:00
-/
module

public import CatLib.FusionRing.ActionSpan
public import Mathlib.Algebra.Central.End

/-! # The action algebra over a field of character values

The trace pairing descends spanning families without assuming that
the representation is realizable over the field of values. Projection
of coefficients to that field preserves all pairings with the ring.
-/

@[expose] public section
noncomputable section
namespace CatLib.ActionSpan
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {A : Type*} [Ring A] {L : Type*} [Field L] [CharZero L]
    {V : Type*} [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    (ρ : A →+* End L V) (K : IntermediateField ℚ L)
    (ht : ∀ a, LinearMap.trace L V (ρ a) ∈ K)
local notation "B" => algebra ρ K

omit [FiniteDimensional L V] in
include ht in
theorem trace_mem {x : End L V} (h : x ∈ B) : LinearMap.trace L V x ∈ K := by
  change x ∈ (B).toSubmodule at h
  rw [algebra_eq_span] at h
  induction h using Submodule.span_induction with
  | mem x e => obtain ⟨a,rfl⟩ := e; exact ht a
  | zero => simp
  | add _ _ _ _ i j => rw [map_add]; exact K.add_mem i j
  | smul c x _ i =>
    change LinearMap.trace L V ((c : L) • x) ∈ K
    rw [map_smul,smul_eq_mul]
    exact K.mul_mem c.property i

variable [Nontrivial V] [IsAlgClosed L]
    (irr : ∀ W : Submodule L V, (∀ a : A, ∀ v ∈ W, ρ a v ∈ W) → W = ⊥ ∨ W = ⊤)

omit [Nontrivial V] [IsAlgClosed L] in
include ht in
/-- Project one operator onto a spanning K-subspace, retaining every
trace pairing with the action algebra that already belongs to K. -/
theorem project (J : Submodule K (End L V)) (le : J ≤ (B).toSubmodule)
    (d : ⊤ ≤ Submodule.span L (J : Set (End L V))) (x : End L V) :
    ∃ y ∈ J, ∀ z ∈ B, LinearMap.trace L V (x * z) ∈ K →
      LinearMap.trace L V (y * z) = LinearMap.trace L V (x * z) := by
  let b := Basis.ofSpan d
  have mem (i) : b i ∈ J := Basis.ofSpan_subset d ⟨i,rfl⟩
  let u := Algebra.linearMap K L
  obtain ⟨p,hp⟩ := u.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K L).injective)
  have fix (x : L) (hx : x ∈ K) : (p x : L) = x :=
    congrArg u (show p (u ⟨x,hx⟩) = ⟨x,hx⟩ from LinearMap.congr_fun hp _)
  have scalar (x z : L) (hz : z ∈ K) : (p (x*z) : L) = (p x : L) * z := by
    rw [mul_comm,mul_comm (p x : L)]
    exact congrArg u (p.map_smul (⟨z,hz⟩ : K) x)
  let y := ∑ i, p (b.repr x i) • b i
  refine ⟨y,Submodule.sum_mem _ (fun i _ => J.smul_mem _ (mem i)),?_⟩
  intro z hz hx
  have rational (v : End L V) (hv : v ∈ B) : LinearMap.trace L V (v * z) ∈ K :=
    trace_mem ρ K ht ((B).mul_mem hv hz)
  have e := congrArg (fun a => LinearMap.trace L V (a * z)) (b.sum_repr x)
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul] at e
  rw [← fix _ hx,← e,map_sum]
  unfold y
  rw [Finset.sum_mul,map_sum,IntermediateField.coe_sum]
  apply Finset.sum_congr rfl
  intro i _
  change LinearMap.trace L V (((p (b.repr x i) : L) • b i) * z) = _
  rw [smul_mul_assoc,map_smul,smul_eq_mul]
  exact (scalar _ _ (rational (b i) (le (mem i)))).symm

include ht irr

/-- A K-subspace of the action algebra spanning the endomorphisms
over L already contains the entire action algebra. -/
theorem descent (J : Submodule K (End L V)) (le : J ≤ (B).toSubmodule)
    (d : ⊤ ≤ Submodule.span L (J : Set (End L V))) : (B).toSubmodule ≤ J := by
  intro x hx
  obtain ⟨y,hy,e⟩ := project ρ K ht J le d x
  have eq : y = x := trace_separates ρ irr fun a =>
    e (ρ a) (action_mem ρ K a) (trace_mem ρ K ht ((B).mul_mem hx (action_mem ρ K a)))
  exact eq ▸ hy

theorem finite : FiniteDimensional K (B) := by
  let b := Basis.ofSpan (dense ρ irr)
  have le : Submodule.span K (Set.range b) ≤ (B).toSubmodule := by
    rw [algebra_eq_span]
    exact Submodule.span_mono (Basis.ofSpan_subset _)
  have e := descent ρ K ht irr _ le
    (b.span_eq.ge.trans (Submodule.span_mono (Submodule.subset_span)))
  have eq := le.antisymm e
  change FiniteDimensional K (B).toSubmodule
  rw [← eq]
  exact Module.Finite.of_fg (Submodule.fg_span (Set.finite_range b))

theorem central : Algebra.IsCentral K (B) where
  out := by
    intro x hx
    have c : x.val ∈ Subalgebra.center L (End L V) := by
      rw [Subalgebra.mem_center_iff]
      intro y
      have hy := dense ρ irr (show y ∈ (⊤ : Submodule L (End L V)) from trivial)
      induction hy using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨b,rfl⟩ := ha
        exact congrArg Subtype.val (Subalgebra.mem_center_iff.mp hx ⟨ρ b,action_mem ρ K b⟩)
      | zero => rw [zero_mul,mul_zero]
      | add _ _ _ _ i j => rw [add_mul,mul_add,i,j]
      | smul c _ _ i => rw [smul_mul_assoc,mul_smul_comm,i]
    obtain ⟨z,hz⟩ := Algebra.IsCentral.out c
    have val : z • (1 : End L V) = x.val := (Algebra.smul_def z _).trans ((mul_one _).trans hz)
    have tr := trace_mem ρ K ht x.property
    rw [← val,map_smul,LinearMap.trace_one,smul_eq_mul] at tr
    have nz : (finrank L V : L) ≠ 0 := Nat.cast_ne_zero.mpr (Module.finrank_pos.ne')
    have mz : z ∈ K := by
      have h := K.div_mem tr (K.natCast_mem (finrank L V))
      rwa [mul_div_cancel_right₀ z nz] at h
    exact ⟨⟨z,mz⟩,Subtype.ext hz⟩

end CatLib.ActionSpan
