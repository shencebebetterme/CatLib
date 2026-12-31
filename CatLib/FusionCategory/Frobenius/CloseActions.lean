/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:37:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PullbackFans
public import CatLib.FusionCategory.Frobenius.SpectralReturns

/-! # Testing actions that fix a prescribed finite quotient -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association

open Sphere Hodge Hodge.Weighted groupCohomology
variable {n r ℓ p k : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {U : End ℂ V} {f : FreePair}
    {D : Pencil.Chart first (GroupOf r n)} {σ : GroupOf r n →ₜ* GroupOf r n}
    {ρ : Representation ℂ (GroupOf r n) V} {τ : Representation ℂ (Ordered r n) V}

open External Boundary Constituent

open Filter Topology

variable {F : Type} [Group F] [TopologicalSpace F] [DiscreteTopology F]

theorem close_splits (q : GroupOf r n →ₜ* F) :
    ∀ᶠ f in 𝓝 (1 : FreePair), ∀ i j : ℕ, i ≤ j → j ≤ n →
      q (split (ordered r n) f 0 i j) = 1 := by
  have h : ∀ᶠ f in 𝓝 (1 : FreePair), ∀ i j : Fin (n+1),
      q (split (ordered r n) f 0 i j) = 1 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_split _ _ _ _ _
  filter_upwards [h] with f l
  intro i j ij jn
  exact l ⟨i,by omega⟩ ⟨j,by omega⟩

theorem Testing.fixes_quotient (t : Testing κ p r n D f σ)
    (q : GroupOf r n →ₜ* F) (h : ∀ i j, i ≤ j → j ≤ n →
      q (split (ordered r n) f 0 i j) = 1) : ∀ x, q (σ x) = q x := by
  apply on_intervals ((q.comp σ).toMonoidHom.eqLocus q.toMonoidHom)
    (isClosed_eq (q.comp σ).continuous q.continuous)
  intro i j ij jn
  have k := congrArg q (t.moves i j ij jn)
  rw [map_mul,map_mul,h _ _ ij jn,one_mul,mul_one] at k
  exact k

/-- The testing action can be chosen to respect an arbitrary prescribed
finite quotient of the completion, after fixing the realization. -/
theorem WeightedOrdered.close_action [FiniteDimensional ℂ V] (a : WeightedOrdered r n)
    (c : PlaceContinuous κ.toRingHom ρ) (q : GroupOf r n →ₜ* F) :
    ∃ (p : ℕ) (D : Pencil.Chart Growth.first (GroupOf r n)) (f : FreePair)
      (σ : GroupOf r n →ₜ* GroupOf r n), Testing κ p r n D f σ ∧
        D.GoodPrime p ∧ ℓ ≠ p ∧ Avoids κ p ρ ∧ ∀ x, q (σ x) = q x := by
  obtain ⟨D,test⟩ := a
  obtain ⟨N,bound⟩ := eventually_atTop.mp (eventually_avoids c)
  obtain ⟨p,hp,b⟩ := Nat.exists_infinite_primes (max N (max ℓ (Nat.card (Equiv.Perm D.Sheets))+1))
  obtain ⟨W,sub,op,one⟩ := mem_nhds_iff.mp (close_splits q)
  obtain ⟨f,v,σ,t⟩ := test ℓ κ p b (by omega) W op one
  exact ⟨p,D,f,σ,t,⟨b,by omega⟩,by omega,bound p (by omega) b,t.fixes_quotient q (sub v)⟩

variable {i j : ℕ}

theorem Testing.meridian_conjugate (t : Testing κ p r n D f σ)
    (ij : i ≤ j) (jn : j ≤ n) (k : ℕ) :
    ∃ g, g * σ^[k] (External.Companion.incl _ (meridian r n i j)) =
      External.Companion.incl _ (meridian r n i j) * g := by
  rw [← ordered_t]
  induction k with
  | zero => exact ⟨1,by rw [iterate_zero_apply,one_mul,mul_one]⟩
  | succ k ih =>
    obtain ⟨g,e⟩ := ih
    refine ⟨split (ordered r n) f 0 i j * σ g,?_⟩
    rw [iterate_succ_apply',mul_assoc,← map_mul,e,map_mul,← mul_assoc,t.moves _ _ ij jn,mul_assoc]

end Association

end CatLib.Frobenius.Growth
