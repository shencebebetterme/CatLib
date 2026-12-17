/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:34:55 +08:00
-/
module

public import CatLib.FusionRing.TraceField
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Descent from a multiplicity-one constituent

If a family of elements of the action algebra has a common kernel
of dimension one, project onto the trace field starting from any
projection onto that line. The projected operator still has trace
one and still takes values in the common kernel. This also works
for a simultaneous eigenspace, with eigenvalues in the trace field,
without assuming that the operators commute or are diagonalizable.
-/

@[expose] public section
noncomputable section
namespace CatLib.ActionSpan
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {A : Type*} [Ring A] {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {V : Type*} [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    (ρ : A →+* End L V) (K : IntermediateField ℚ L)
    (ht : ∀ a, LinearMap.trace L V (ρ a) ∈ K)
    (irr : ∀ W : Submodule L V, (∀ a : A, ∀ v ∈ W, ρ a v ∈ W) → W = ⊥ ∨ W = ⊤)
    {ι : Type*}
local notation "B" => algebra ρ K

include ht irr

theorem rank_one_of_common_kernel (X : ι → End L V) (hX : ∀ i, X i ∈ B)
    {v : V} (hv : v ≠ 0) (zero : ∀ i, X i v = 0)
    (one : ∀ y, (∀ i, X i y = 0) → ∃ c : L, c • v = y) :
    ∃ f : V →ₗ[L] L, f ≠ 0 ∧ f.smulRight v ∈ Submodule.span K (Set.range ρ) := by
  let : Nontrivial V := ⟨⟨v,0,hv⟩⟩
  obtain ⟨φ,e⟩ := Module.Projective.exists_dual_eq_one L hv
  let P := φ.smulRight v
  have tr : LinearMap.trace L V P = 1 := (LinearMap.trace_smulRight _ _).trans e
  have d : ⊤ ≤ Submodule.span L ((B).toSubmodule : Set (End L V)) :=
    (dense ρ irr).trans (Submodule.span_mono (by rintro _ ⟨a,rfl⟩; exact action_mem ρ K a))
  obtain ⟨y,hy,pair⟩ := project ρ K ht (B).toSubmodule le_rfl d P
  have ytr : LinearMap.trace L V y = 1 := by
    simpa [tr] using pair 1 (B).one_mem (by simp [tr])
  have annihilator (i : ι) : X i * y = 0 := by
    have z : X i * P = 0 := by ext; simp [P,zero]
    apply trace_separates ρ irr
    intro a
    have h : LinearMap.trace L V (P * (ρ a * X i)) = 0 := by
      rw [← mul_assoc,LinearMap.trace_mul_comm,← mul_assoc,z,zero_mul,map_zero]
    rw [zero_mul,map_zero,mul_assoc,LinearMap.trace_mul_comm,mul_assoc,
      pair _ ((B).mul_mem (action_mem ρ K a) (hX i)) (by rw [h]; exact K.zero_mem),h]
  have eq : (φ.comp y).smulRight v = y := by
    ext u
    obtain ⟨c,hc⟩ := one (y u) (fun i => LinearMap.congr_fun (annihilator i) u)
    rw [LinearMap.smulRight_apply,LinearMap.comp_apply,← hc,map_smul,e,smul_eq_mul,mul_one]
  refine ⟨φ.comp y,?_,by rw [eq,← algebra_eq_span]; exact hy⟩
  intro z
  rw [← eq,z,LinearMap.trace_smulRight,LinearMap.zero_apply] at ytr
  exact zero_ne_one ytr

theorem rank_one_of_eigenspace (a : ι → A) (eigen : ι → L) (hl : ∀ i, eigen i ∈ K)
    (one : finrank L (⨅ i, Module.End.eigenspace (ρ (a i)) (eigen i) : Submodule L V) = 1) :
    ∃ (v : V) (f : V →ₗ[L] L), v ≠ 0 ∧ f ≠ 0 ∧
      f.smulRight v ∈ Submodule.span K (Set.range ρ) := by
  let W := ⨅ i, Module.End.eigenspace (ρ (a i)) (eigen i)
  let X (i : ι) := ρ (a i) - eigen i • (1 : End L V)
  have mem (y : V) : y ∈ W ↔ ∀ i, X i y = 0 := by
    simp only [W,Submodule.mem_iInf,Module.End.mem_eigenspace_iff,X,
      LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,sub_eq_zero]
  have hX (i : ι) : X i ∈ B :=
    (B).sub_mem (action_mem ρ K _) ((B).toSubmodule.smul_mem (⟨eigen i,hl i⟩ : K) (B).one_mem)
  have : Nontrivial W := Module.finrank_pos_iff.mp (one.symm ▸ Nat.one_pos)
  obtain ⟨v,hv⟩ := exists_ne (0 : W)
  have vne : v.val ≠ 0 := fun z => hv (Subtype.ext z)
  obtain ⟨f,hf,m⟩ := rank_one_of_common_kernel ρ K ht irr X hX vne ((mem v).mp v.property) (by
    intro y hy
    obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp one ⟨y,(mem y).mpr hy⟩
    exact ⟨c,congrArg Subtype.val hc⟩)
  exact ⟨v,f,vne,hf,m⟩

end CatLib.ActionSpan
