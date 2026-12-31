/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:13:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiveFailure

/-! # A five-point obstruction gives infinitely many traces at a single word -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open Sphere Hodge Hodge.Weighted groupCohomology Boundary External
variable {n r ℓ p : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {f : FreePair}
    {D : Pencil.Chart Growth.first (GroupOf r n)} {σ : GroupOf r n →ₜ* GroupOf r n}
    {ρ : Representation ℂ (GroupOf r n) V} {τ : Representation ℂ (Ordered r n) V}
    {δ : GroupOf r 4 →ₜ* GroupOf r 4}

namespace Move
variable {π : Representation ℂ (GroupOf r 4) V}
    {μ : Hodge.Weighted.Weights (Ordered r 4)} {P : End ℂ V}

variable {D₅ : Pencil.Chart Growth.first (GroupOf r 5)} {σ₅ : GroupOf r 5 →ₜ* GroupOf r 5}
    {R : Representation ℂ (GroupOf r 5) V} {A : Representation ℂ (Ordered r 5) V}
    [FiniteDimensional ℂ V]


theorem iterate (hr : 0 < r) (a : Aligned f δ) (t : Testing κ p r 5 D₅ f σ₅)
    (c : PlaceContinuous κ.toRingHom R) (h : ¬ AtPlace κ (discrete R)) (j : ℕ) :
    ¬ AtPlace κ (translate σ₅ R j) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    have e : Pencil.power σ₅.toMonoidHom (j+1) =
        (Pencil.power σ₅.toMonoidHom j).comp σ₅.toMonoidHom := by
      apply MonoidHom.ext
      intro x
      rw [Pencil.power_iterate,MonoidHom.comp_apply,Pencil.power_iterate,iterate_succ_apply]
    rw [translate,e]
    exact fun b => ih (reflect hr a t (Orbit.cont c σ₅ j ⟨j,by omega⟩) b)

def LocalType (A B : Representation ℂ (Ordered r 5) V) : Prop :=
  B.IsSemisimpleRepresentation ∧
  Submodule.span ℂ (Set.range B) = Submodule.span ℂ (Set.range A) ∧
  ∀ u v, u ≤ v → v ≤ 5 → ∃ L : End ℂ V, IsUnit L ∧
    L * B (meridian r 5 u v) = A (meridian r 5 u v) * L

open Filter Topology
theorem orbit (hr : 0 < r) (w : UniformOrdered r)
    (c : PlaceContinuous κ.toRingHom R) (s : (discrete R).IsSemisimpleRepresentation)
    (h : ¬ AtPlace κ (discrete R))
    {F : Type} [Group F] [TopologicalSpace F] [DiscreteTopology F] (z : GroupOf r 5 →ₜ* F) :
    ∃ (σ : GroupOf r 5 →ₜ* GroupOf r 5) (g : Ordered r 5),
      (∀ x, z (σ x) = z x) ∧ (Set.range fun j => character (translate σ R j) g).Infinite ∧
        ∀ j, LocalType (discrete R) (translate σ R j) ∧ Fault (translate σ R j) := by
  obtain ⟨d,test⟩ := w
  let D := d 5 (by decide)
  obtain ⟨N,bound⟩ := eventually_atTop.mp (eventually_avoids c)
  obtain ⟨p,hp,b⟩ := Nat.exists_infinite_primes (max N (max ℓ (Nat.card (Equiv.Perm D.Sheets))+1))
  obtain ⟨W,sub,op,one⟩ := mem_nhds_iff.mp (close_splits z)
  obtain ⟨f,v,m⟩ := test ℓ κ p b (by omega) W op one
  obtain ⟨σ,t⟩ := m 5 (by decide)
  obtain ⟨γ,l⟩ := m 4 (by decide)
  obtain ⟨δ,a⟩ := aligned l
  have q : D.GoodPrime p := ⟨b,by omega⟩
  obtain ⟨g,u⟩ := varying_trace t q (by omega) c (bound p (by omega) b) s
    (fun y => h (periodic κ hr s y))
  refine ⟨σ,g,t.fixes_quotient z (sub v),u,fun j => ?_⟩
  have eq := translate_span t c j
  have ss := (RepresentationTheory.semisimple_iff_of_span_eq _ _ eq).mpr s
  refine ⟨⟨ss,eq,?_⟩,fault_of_failure ss (iterate hr a t c h j)⟩
  intro i k ik kn
  obtain ⟨x,e⟩ := t.meridian_conjugate ik kn j
  refine ⟨R x,(Group.isUnit x).map R,?_⟩
  rw [translate_apply,← map_mul,e,map_mul]
  rfl

end Move

end Association

end CatLib.Frobenius.Growth
