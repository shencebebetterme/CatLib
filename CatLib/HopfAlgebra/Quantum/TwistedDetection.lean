/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 04:21:13 +08:00
-/
module

public import CatLib.HopfAlgebra.Kernel
public import CatLib.HopfAlgebra.Quantum.TwistHopfAlgebra
public import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-! # Detection of twisted grouplikes by representations of simple Hopf algebras -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedBy
open Coalgebra HopfAlgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
    {J : (H ⊗[k] H)ˣ} (hJ : IsBialgebraTwist k J)

def relation (g : H) := TwoSidedIdeal.span ({g - 1} : Set H)

variable {A : Type*} [Ring A] [Algebra k A]

theorem killed {g : H} (ρ : H →ₐ[k] A) (h : ρ g = 1)
    {x : H} (hx : x ∈ (relation g).asIdeal) : ρ x = 0 := by
  have le : relation g ≤ TwoSidedIdeal.ker ρ := by
    apply TwoSidedIdeal.span_le.mpr
    rintro _ (rfl : _ = g - 1)
    exact (TwoSidedIdeal.mem_ker ρ).mpr (by rw [map_sub,h,map_one,sub_self])
  exact (TwoSidedIdeal.mem_ker ρ).mp (le hx)

theorem identifies (g : H) : Ideal.Quotient.mkₐ k (relation g).asIdeal g = 1 := by
  rw [← map_one (Ideal.Quotient.mkₐ k (relation g).asIdeal),← sub_eq_zero,← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (show g - 1 ∈ relation g from TwoSidedIdeal.subset_span rfl)

theorem conjugate {B : Type*} [Ring B] [Algebra k B] (q : B →ₐ[k] A)
    (t : Bˣ) (x : B) (e : q (t.inv * x * t.val) = 1) : q x = 1 := by
  calc
    q x = q (t.val * (t.inv * x * t.val) * t.inv) := by simp [mul_assoc]
    _ = 1 := by rw [map_mul,map_mul,e,mul_one,← map_mul,t.val_inv,map_one]

theorem delta {g : H} (hg : letI := hopfAlgebra hJ
    IsGroupLikeElem k (show TwistedBy J from g)) (ρ : H →ₐ[k] A) (h : ρ g = 1) :
    Algebra.TensorProduct.map ρ ρ (comul (R := k) g) = 1 := by
  let := hopfAlgebra hJ
  apply conjugate _ J
  have e : J.inv * comul (R := k) g * J.val = g ⊗ₜ[k] g := hg.comul_eq_tmul_self
  rw [e,Algebra.TensorProduct.map_tmul,h,Algebra.TensorProduct.one_def]

theorem antipode_image {g : H} (hg : letI := hopfAlgebra hJ
    IsGroupLikeElem k (show TwistedBy J from g)) (ρ : H →ₐ[k] A) (h : ρ g = 1) :
    ρ (antipode k g) = 1 := by
  let := hopfAlgebra hJ
  apply conjugate _ (antipodeUnit hJ)
  have e : (antipodeUnit hJ).inv * antipode k g * (antipodeUnit hJ).val * g = 1 := by
    rw [mul_assoc (antipodeUnit hJ).inv (antipode k g) (antipodeUnit hJ).val]
    exact hg.antipode_mul_cancel
  have t := congrArg ρ e
  rw [map_mul,h,mul_one,map_one] at t
  exact t

theorem hopf_relation {g : H} (hg : letI := hopfAlgebra hJ
    IsGroupLikeElem k (show TwistedBy J from g)) :
    Ideal.IsHopfIdeal k (relation g).asIdeal := by
  let := hopfAlgebra hJ
  let q := Ideal.Quotient.mkₐ k (relation g).asIdeal
  have hq : q g = 1 := identifies g
  refine { toIsCoideal := ⟨?_,?_⟩, antipode_mem := ?_ }
  · exact fun _ hx => killed (Bialgebra.counitAlgHom k H) hg.counit_eq_one hx
  · exact fun _ hx => killed ((Algebra.TensorProduct.map q q).comp (Bialgebra.comulAlgHom k H))
      (delta hJ hg q hq) hx
  · intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (antipode k x) = 0
    change x ∈ TwoSidedIdeal.span ({g - 1} : Set H) at hx
    induction hx using TwoSidedIdeal.span_induction with
    | mem x hx =>
      obtain rfl : x = g - 1 := hx
      rw [map_sub,map_sub,antipode_image hJ hg q hq,antipode_one,map_one,sub_self]
    | zero => rw [map_zero,map_zero]
    | neg _ _ h => rw [map_neg,map_neg,h,neg_zero]
    | add _ _ _ _ a b => rw [map_add,map_add,a,b,zero_add]
    | left_absorb _ _ _ h => rw [antipode_mul_antidistrib,map_mul,h,zero_mul]
    | right_absorb _ _ _ h => rw [antipode_mul_antidistrib,map_mul,h,mul_zero]

theorem detects (simple : ∀ {L : Type u} [Ring L] [HopfAlgebra k L] (f : H →ₐc[k] L),
    f.toAlgHom ≠ (Algebra.ofId k L).comp (Bialgebra.counitAlgHom k H) → Function.Injective f)
    (ρ : H →ₐ[k] A) (nontriv : ρ ≠ (Algebra.ofId k A).comp (Bialgebra.counitAlgHom k H))
    {g : H} (hg : letI := hopfAlgebra hJ
    IsGroupLikeElem k (show TwistedBy J from g)) (h : ρ g = 1) : g = 1 := by
  let := hopf_relation hJ hg
  let q := Bialgebra.Quotient.mkBialgHom (R := k) (relation g).asIdeal
  have nq : q.toAlgHom ≠ (Algebra.ofId k _).comp (Bialgebra.counitAlgHom k H) := by
    intro e
    apply nontriv
    apply AlgHom.ext
    intro x
    let t := (Bialgebra.counitAlgHom k H) x
    have hx : q (x - algebraMap k H t) = 0 := by
      rw [map_sub,AlgHomClass.commutes,sub_eq_zero]
      exact DFunLike.congr_fun e x
    have hz := killed ρ h (Ideal.Quotient.eq_zero_iff_mem.mp hx)
    rw [map_sub,AlgHomClass.commutes,sub_eq_zero] at hz
    exact hz
  apply simple q nq
  rw [map_one]
  exact identifies (k := k) g

end CatLib.TwistedBy
