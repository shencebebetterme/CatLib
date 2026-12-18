/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:42:25 +08:00
-/
module

public import CatLib.HopfAlgebra.PointedCoradical

/-! # Nilpotence of convolution maps vanishing on grouplikes -/

@[expose] public section
noncomputable section
namespace CatLib.IsPointedCoalgebra
open Module Coalgebra WithConv
open scoped RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

variable {k C A : Type*} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
    [Ring A] [Algebra k A] [FiniteDimensional k A] (pt : IsPointedCoalgebra k C)
local notation "D" => WithConv (Module.Dual k C)
local notation "J" => Ring.jacobson (D)
include pt

/-- The scalar coefficients of the n-th power lie in the n-th radical power. -/
theorem coefficient_mem {f : WithConv (C →ₗ[k] A)} (h : ∀ g : GroupLike k C, f.ofConv g.val = 0)
    (n : ℕ) (φ : Module.Dual k A) : toConv (φ.comp (f^n).ofConv) ∈ (J)^n := by
  classical
  induction n generalizing φ with
  | zero => simp [Submodule.pow_zero]
  | succ n ih =>
    let b := Module.finBasis k A
    let p (i : Fin (finrank k A)) := toConv ((b.coord i).comp (f^n).ofConv)
    let q (i : Fin (finrank k A)) :=
      toConv (φ.comp ((LinearMap.mulLeft k (b i)).comp f.ofConv))
    have e : toConv (φ.comp (f^(n+1)).ofConv) = ∑ i, p i * q i := by
      apply WithConv.ext
      ext x
      let r := ℛ k x
      rw [pow_succ,ofConv_toConv,LinearMap.comp_apply,r.convMul_apply,map_sum]
      have sum (s : Fin (finrank k A) → D) :
          (∑ i, s i).ofConv x = ∑ i, (s i).ofConv x :=
        map_sum ((LinearMap.applyₗ (R := k) (M₂ := k) x).comp
          (WithConv.linearEquiv k (Module.Dual k C)).toLinearMap) s _
      rw [sum]
      simp only [r.convMul_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have w := congrArg (fun a => φ (a * f.ofConv (r.right j)))
        (b.sum_repr ((f^n).ofConv (r.left j)))
      simpa [p,q,Finset.sum_mul,smul_mul_assoc,-Module.Basis.sum_repr] using w.symm
    rw [e,Submodule.pow_succ]
    apply Submodule.sum_mem
    intro i _
    refine Ideal.mul_mem_mul (ih _) (pt.mem_jacobson_of_vanishes_on_groupLike ?_)
    intro g
    simp [q,h]

/-- The kernel of restriction to grouplikes consists of nilpotents. -/
theorem nilpotent [FiniteDimensional k C] {f : WithConv (C →ₗ[k] A)}
    (h : ∀ g : GroupLike k C, f.ofConv g.val = 0) : IsNilpotent f := by
  let : FiniteDimensional k (D) := Module.Finite.equiv (WithConv.linearEquiv k (Dual k C)).symm
  let : IsArtinianRing (D) := IsArtinianRing.of_finite k (D)
  obtain ⟨n,hn⟩ := (IsSemiprimaryRing.isNilpotent : IsNilpotent (J))
  refine ⟨n, WithConv.ext (LinearMap.ext fun x => ?_)⟩
  change (f^n).ofConv x = 0
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro φ
  have q := pt.coefficient_mem h n φ
  rw [hn,Ideal.zero_eq_bot, Submodule.mem_bot] at q
  exact congrArg (fun a : D => a.ofConv x) q

end CatLib.IsPointedCoalgebra
