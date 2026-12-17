/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:29:13 +08:00
-/
module

public import CatLib.FusionRing.TraceField
public import Mathlib.RingTheory.SimpleRing.Congr
public import Mathlib.Algebra.BrauerGroup.Defs

/-! # The central simple algebra attached to an irreducible character

An ideal containing a nonzero operator spans the full algebra after
extension. Multiplication on the left and right creates every rank-one
operator. Descending that span proves simplicity over the trace field.
-/

@[expose] public section
noncomputable section
namespace CatLib.ActionSpan
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {A : Type*} [Ring A] {L : Type*} [Field L] [CharZero L]
    {V : Type*} [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    (ρ : A →+* End L V) (K : IntermediateField ℚ L)
    (ht : ∀ a, LinearMap.trace L V (ρ a) ∈ K)
    [Nontrivial V] [IsAlgClosed L]
    (irr : ∀ W : Submodule L V, (∀ a : A, ∀ v ∈ W, ρ a v ∈ W) → W = ⊥ ∨ W = ⊤)

local notation "B" => algebra ρ K

omit [CharZero L] in
include irr in
theorem full_of_sandwich (J : Submodule L (End L V)) {x : End L V} (hx : x ≠ 0)
    (h : ∀ a b, ρ a * x * ρ b ∈ J) : ⊤ ≤ J := by
  have mul (a b : End L V) : a * x * b ∈ J := by
    have ha := dense ρ irr (show a ∈ (⊤ : Submodule L (End L V)) from trivial)
    have hb := dense ρ irr (show b ∈ (⊤ : Submodule L (End L V)) from trivial)
    induction ha, hb using Submodule.span_induction₂ with
    | mem_mem a b e f =>
      obtain ⟨a,rfl⟩ := e
      obtain ⟨b,rfl⟩ := f
      exact h a b
    | zero_left => simp
    | zero_right => simp
    | add_left _ _ _ _ _ _ i j => rw [add_mul,add_mul]; exact J.add_mem i j
    | add_right _ _ _ _ _ _ i j => rw [mul_add]; exact J.add_mem i j
    | smul_left c _ _ _ _ i => rw [smul_mul_assoc,smul_mul_assoc]; exact J.smul_mem c i
    | smul_right c _ _ _ _ i => rw [mul_smul_comm]; exact J.smul_mem c i
  obtain ⟨v,hv⟩ : ∃ v, x v ≠ 0 := not_forall.mp (fun e => hx (LinearMap.ext e))
  obtain ⟨φ,e⟩ := Module.Projective.exists_dual_eq_one L hv
  have one (u : V) (f : V →ₗ[L] L) : f.smulRight u ∈ J := by
    have eq : φ.smulRight u * x * f.smulRight v = f.smulRight u := by
      ext
      simp [e]
    exact eq ▸ mul _ _
  intro y _
  let b := Module.finBasis L V
  have eq : ∑ i, (b.coord i).smulRight (y (b i)) = y := by
    apply b.ext
    intro i
    simp [LinearMap.sum_apply, Basis.coord_apply, Basis.repr_self,Finsupp.single_apply]
  rw [← eq]
  exact Submodule.sum_mem _ (fun i _ => one _ _)

include ht irr in
theorem simple : IsSimpleRing (B) := by
  refine isSimpleRing_iff_isTwoSided_imp.mpr ⟨inferInstance,?_⟩
  intro I hi
  by_cases z : I = ⊥
  · exact .inl z
  right
  obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot z
  let J := (I.restrictScalars K).map (B).val.toLinearMap
  have le : J ≤ (B).toSubmodule := by
    rintro _ ⟨b,_,rfl⟩
    exact b.property
  have d : ⊤ ≤ Submodule.span L (J : Set (End L V)) := by
    apply full_of_sandwich ρ irr _ (x := x.val) (fun e => nz (Subtype.ext e))
    intro a b
    let u : B := ⟨ρ a,action_mem ρ K a⟩
    let v : B := ⟨ρ b,action_mem ρ K b⟩
    apply Submodule.subset_span
    exact ⟨u * x * v,I.mul_mem_right v (I.mul_mem_left u hx),rfl⟩
  apply top_unique
  intro y _
  obtain ⟨b,hb,e⟩ := descent ρ K ht irr J le d (show y.val ∈ (B).toSubmodule from y.property)
  exact (show b = y from Subtype.ext e) ▸ (show b ∈ I from hb)

/-- The trace-field obstruction to descent, as a Mathlib central simple algebra. -/
def centralSimple (ht : ∀ a, LinearMap.trace L V (ρ a) ∈ K)
    (irr : ∀ W : Submodule L V, (∀ a : A, ∀ v ∈ W, ρ a v ∈ W) → W = ⊥ ∨ W = ⊤) :
    CSA K where
  toAlgCat := AlgCat.of K (B)
  isCentral := central ρ K ht irr
  isSimple := simple ρ K ht irr
  fin_dim := finite ρ K ht irr

end CatLib.ActionSpan
