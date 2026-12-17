/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:06:24 +08:00
-/
module

public import CatLib.FusionRing.IrreducibleMatrix
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Algebra.Ring.Action.Group

/-! # Semilinear lifts of character symmetries

An automorphism fixing the character of an irreducible representation
identifies its conjugate with itself. For a group of automorphisms with
open point stabilizers these identifications can be chosen locally
constantly. They need not respect multiplication.
-/

@[expose] public section
noncomputable section
namespace CatLib.ActionSpan
open Module Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {A : Type*} [Ring A] {Ω : Type*} [Field Ω]
    {G : Type*} [Group G] [TopologicalSpace G] [MulSemiringAction G Ω]
    {I : Type*} [Fintype I] [DecidableEq I]
    (M : A →+* Matrix I I Ω) (lc : ∀ x : Ω, IsLocallyConstant (fun g : G => g • x))

/-- Apply a scalar automorphism to the entries of an integral ring action. -/
def twistMatrix (g : G) : A →+* Matrix I I Ω :=
  (MulSemiringAction.toRingHom G Ω g).mapMatrix.comp M

include lc in
theorem twistMatrix_locallyConstant {J : Type*} [Finite J] (b : Basis J ℤ A) :
    IsLocallyConstant (twistMatrix M (G := G)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have h : ∀ᶠ t in 𝓝 g, ∀ j i l, t • M (b j) i l = g • M (b j) i l :=
    eventually_all.mpr fun j => eventually_all.mpr fun i => eventually_all.mpr fun l =>
      (lc _).eventually_eq g
  filter_upwards [h] with t ht
  have e : (twistMatrix M t).toAddMonoidHom.toIntLinearMap =
      (twistMatrix M g).toAddMonoidHom.toIntLinearMap :=
    b.ext fun j => Matrix.ext (ht j)
  exact RingHom.ext fun x => LinearMap.congr_fun e x

variable [Nonempty I] [IsAlgClosed Ω] [CharZero Ω]
    (irr : ∀ U : Submodule Ω (I → Ω),
      (∀ a : A, ∀ v ∈ U, matrixAction M a v ∈ U) → U = ⊥ ∨ U = ⊤)
    (trace_fixed : ∀ (g : G) a, g • (M a).trace = (M a).trace)

include irr lc trace_fixed in
/-- Lift field automorphisms to semilinear bijections commuting with
the action. The lifts vary locally constantly on each vector. -/
theorem semilinear_lifts {J : Type*} [Finite J] (b : Basis J ℤ A) :
    ∃ T : G → ((I → Ω) ≃+ (I → Ω)),
      (∀ g (c : Ω) v, T g (c • v) = (g • c) • T g v) ∧
      (∀ g a v, T g (matrixAction M a v) = matrixAction M a (T g v)) ∧
      (∀ v, IsLocallyConstant (fun g => T g v)) := by
  let conjugate := Set.range (twistMatrix M (G := G))
  have lift (N : conjugate) : ∃ e : (I → Ω) ≃ₗ[Ω] (I → Ω),
      ∀ a v, e (matrixAction N.val a v) = matrixAction M a (e v) := by
    obtain ⟨g,hg⟩ := N.property
    rw [← hg]
    obtain ⟨e,he⟩ := equiv_of_trace (matrixAction M) (matrixAction (twistMatrix M g)) irr
      (fun a => by
        change LinearMap.trace Ω _ (M a).toLin' =
          LinearMap.trace Ω _ ((M a).map (MulSemiringAction.toRingHom G Ω g)).toLin'
        rw [Matrix.trace_toLin'_eq,Matrix.trace_toLin'_eq,← AddMonoidHom.map_trace]
        exact (trace_fixed g a).symm)
    refine ⟨e.symm, fun a v => e.injective ?_⟩
    rw [he,e.apply_symm_apply,e.apply_symm_apply]
  choose e he using lift
  let N (g : G) : conjugate := ⟨twistMatrix M g,g,rfl⟩
  let coord (g : G) : (I → Ω) ≃+ (I → Ω) :=
    AddEquiv.piCongrRight fun _ => (MulSemiringAction.toRingEquiv G Ω g).toAddEquiv
  let T (g : G) := (coord g).trans (e (N g)).toAddEquiv
  have apply (g : G) v : T g v = e (N g) (coord g v) := rfl
  refine ⟨T,?_,?_,?_⟩
  · intro g c v
    have h : coord g (c • v) = (g • c) • coord g v :=
      funext fun i => smul_mul' g c (v i)
    rw [apply,apply,h,map_smul]
  · intro g a v
    have h : coord g (matrixAction M a v) = matrixAction (N g).val a (coord g v) :=
      funext (RingHom.map_mulVec (MulSemiringAction.toRingHom G Ω g) (M a) v)
    rw [apply,apply,h,he]
  · intro v
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    have h : ∀ᶠ t in 𝓝 g, ∀ i, t • v i = g • v i :=
      eventually_all.mpr fun i => (lc _).eventually_eq g
    filter_upwards [h,(twistMatrix_locallyConstant M lc b).eventually_eq g] with t ht ht'
    rw [apply,apply,show N t = N g from Subtype.ext ht',
      show coord t v = coord g v from funext ht]

end CatLib.ActionSpan
