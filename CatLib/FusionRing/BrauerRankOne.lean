/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:31:10 +08:00
-/
module

public import CatLib.FusionRing.BrauerCompression
public import CatLib.FusionRing.TraceCentralSimple

/-! # A rank-one action matrix from Brauer splitting

The matrix compression identity forces the operator to have rank
one because the given ring acts irreducibly. We use only the
splitting of central simple algebras over the trace field.
-/

@[expose] public section
noncomputable section
namespace CatLib.ActionSpan
open Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u v
variable {A : Type*} [Ring A] {L : Type u} [Field L]
    {V : Type v} [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    [Nontrivial V] [IsAlgClosed L] (ρ : A →+* End L V)
    (irr : ∀ W : Submodule L V, (∀ a : A, ∀ v ∈ W, ρ a v ∈ W) → W = ⊥ ∨ W = ⊤)

include irr

theorem rank_one_of_compression (x : End L V) (hx : x ≠ 0)
    (compress : ∀ a, ∃ c : L, x * ρ a * x = c • x) :
    ∃ (v : V) (f : V →ₗ[L] L), v ≠ 0 ∧ f ≠ 0 ∧ f.smulRight v = x := by
  have all (b : End L V) : ∃ c : L, x * b * x = c • x := by
    have h := dense ρ irr (show b ∈ (⊤ : Submodule L (End L V)) from trivial)
    induction h using Submodule.span_induction with
    | mem b e => obtain ⟨a,rfl⟩ := e; exact compress a
    | zero => exact ⟨0,by simp⟩
    | add _ _ _ _ i j =>
      obtain ⟨c,e⟩ := i
      obtain ⟨d,h⟩ := j
      exact ⟨c+d,by rw [mul_add,add_mul,e,h,add_smul]⟩
    | smul z _ _ i =>
      obtain ⟨c,e⟩ := i
      exact ⟨z*c,by rw [mul_smul_comm,smul_mul_assoc,e,mul_smul]⟩
  obtain ⟨v,hv⟩ : ∃ v, x v ≠ 0 := not_forall.mp (fun e => hx (LinearMap.ext e))
  obtain ⟨φ,e⟩ := Module.Projective.exists_dual_eq_one L hv
  obtain ⟨c,hc⟩ := all (φ.smulRight v)
  have eq : x * φ.smulRight v * x = (φ.comp x).smulRight (x v) := by ext; simp
  rw [eq] at hc
  have ce : c = 1 := by
    apply smul_left_injective L hv
    simpa [e] using (LinearMap.congr_fun hc v).symm
  rw [ce,one_smul] at hc
  exact ⟨x v,φ.comp x,hv,fun z => hx (by rw [← hc,z]; ext; simp),hc⟩

variable [CharZero L] (K : IntermediateField ℚ L)

theorem rank_one_of_trivial_brauer
    (ht : ∀ a, LinearMap.trace L V (ρ a) ∈ K)
    (split : Subsingleton (BrauerGroup.{u,max u v} K)) :
    ∃ (v : V) (f : V →ₗ[L] L), v ≠ 0 ∧ f ≠ 0 ∧
      f.smulRight v ∈ Submodule.span K (Set.range ρ) := by
  obtain ⟨x,nz,c⟩ := compression_of_brauer (centralSimple ρ K ht irr) split
  let y : algebra ρ K := x
  have ne : y.val ≠ 0 := fun h => nz (Subtype.ext h)
  have compress (a : A) : ∃ d : L, y.val * ρ a * y.val = d • y.val := by
    let b : algebra ρ K := ⟨ρ a,action_mem ρ K a⟩
    obtain ⟨z,hz⟩ := c b
    exact ⟨z,congrArg (fun t : algebra ρ K => t.val) hz⟩
  obtain ⟨v,f,hv,hf,e⟩ := rank_one_of_compression ρ irr _ ne compress
  exact ⟨v,f,hv,hf,by rw [e,← algebra_eq_span]; exact y.property⟩

end CatLib.ActionSpan
