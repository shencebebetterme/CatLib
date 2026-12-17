/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:07:35 +08:00
-/
module

public import CatLib.FusionRing.ActionSpan
public import Mathlib.Algebra.Central.End
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.LocallyConstant.Basic

/-! # The scalar cocycle of semilinear lifts

The discrepancy between two successive semilinear lifts and the lift
of the product is linear, hence scalar by Schur's lemma. Associativity
yields the two-cocycle identity. Local constancy is detected on a single
nonzero vector.
-/

@[expose] public section
noncomputable section
namespace CatLib.ActionSpan
open Module
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {A : Type*} [Ring A] {L : Type*} [Field L] [IsAlgClosed L]
    {V : Type*} [AddCommGroup V] [Module L V] [FiniteDimensional L V] [Nontrivial V]
    (ρ : A →+* End L V)
    (irr : ∀ U : Submodule L V, (∀ a : A, ∀ v ∈ U, ρ a v ∈ U) → U = ⊥ ∨ U = ⊤)

include irr in
theorem scalar_of_commutes (x : End L V) (comm : ∀ a v, x (ρ a v) = ρ a (x v)) :
    ∃ c : L, ∀ v, x v = c • v := by
  have h : x ∈ Subalgebra.center L (End L V) := by
    rw [Subalgebra.mem_center_iff]
    intro y
    have hy := dense ρ irr (show y ∈ (⊤ : Submodule L (End L V)) from trivial)
    induction hy using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨b,rfl⟩ := ha
      exact LinearMap.ext fun v => (comm b v).symm
    | zero => rw [zero_mul,mul_zero]
    | add _ _ _ _ i j => rw [add_mul,mul_add,i,j]
    | smul c _ _ i => rw [smul_mul_assoc,mul_smul_comm,i]
  obtain ⟨z,hz⟩ := Algebra.IsCentral.out h
  exact ⟨z,fun v => LinearMap.congr_fun hz.symm v⟩

variable {G : Type*} [Group G] [MulSemiringAction G L]
    (T : G → (V ≃+ V)) (semilin : ∀ g (c : L) v, T g (c • v) = (g • c) • T g v)
    (inter : ∀ g a v, T g (ρ a v) = ρ a (T g v))

include irr semilin inter in
theorem discrepancy (g h : G) :
    ∃ c : Lˣ, ∀ v, T g (T h v) = (c : L) • T (g*h) v := by
  let x : End L V :=
    { toFun := fun v => T g (T h ((T (g*h)).symm v))
      map_add' := by intros; simp only [map_add]
      map_smul' := by
        intro c v
        obtain ⟨w,rfl⟩ := (T (g*h)).surjective v
        let z := (g*h)⁻¹ • c
        have e : c • T (g*h) w = T (g*h) (z • w) := by
          rw [semilin,show (g*h) • z = c from smul_inv_smul _ _]
        rw [e, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, semilin, semilin,
          ← mul_smul, show (g*h) • z = c from smul_inv_smul _ _]
        rfl }
  have apply (v) : x (T (g*h) v) = T g (T h v) := by
    change T g (T h ((T (g*h)).symm _)) = _
    rw [AddEquiv.symm_apply_apply]
  have comm (a v) : x (ρ a v) = ρ a (x v) := by
    obtain ⟨w,rfl⟩ := (T (g*h)).surjective v
    rw [← inter,apply,apply,inter,inter]
  obtain ⟨c,hc⟩ := scalar_of_commutes ρ irr x comm
  have eq (v) := (apply v).symm.trans (hc _)
  have ne : c ≠ 0 := by
    intro z
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    exact hv ((T h).map_eq_zero_iff.mp ((T g).map_eq_zero_iff.mp (by rw [eq,z,zero_smul])))
  exact ⟨Units.mk0 c ne,eq⟩

variable [TopologicalSpace G] [ContinuousMul G]
    (lc : ∀ v, IsLocallyConstant (fun g => T g v))

include irr semilin inter lc in
theorem projective_cocycle :
    ∃ c : G × G → Lˣ, IsLocallyConstant c ∧
      (∀ g h k, (c (g*h,k) : L) * c (g,h) = c (g,h*k) * (g • (c (h,k) : L))) ∧
      (∀ g h v, T g (T h v) = (c (g,h) : L) • T (g*h) v) := by
  choose d hd using discrepancy ρ irr T semilin inter
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  have nz (g : G) : T g v ≠ 0 := fun h => hv ((T g).map_eq_zero_iff.mp h)
  refine ⟨Function.uncurry d, ?_, ?_, hd⟩
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    rintro ⟨g,h⟩
    filter_upwards [((lc v).comp_continuous continuous_snd).eventually_eq (g,h),
      ((lc (T h v)).comp_continuous continuous_fst).eventually_eq (g,h),
      ((lc v).comp_continuous continuous_mul).eventually_eq (g,h)] with p hp hq hr
    apply Units.ext
    apply smul_left_injective L (nz (g*h))
    change (d p.1 p.2 : L) • T (g*h) v = (d g h : L) • T (g*h) v
    rw [← hd g h v, ← show T (p.1*p.2) v = T (g*h) v from hr, ← hd,
      show T p.2 v = T h v from hp]
    exact hq
  · intro g h k
    apply smul_left_injective L (nz (g*h*k))
    change ((d (g*h) k : L) * d g h) • _ = ((d g (h*k) : L) * (g • (d h k : L))) • _
    rw [mul_comm, mul_smul, ← hd, ← hd, hd h, semilin, mul_assoc,
      mul_comm (d g (h*k) : L), mul_smul, ← hd]

end CatLib.ActionSpan
