module

public import CatLib.FusionCategory.Frobenius.GaugeSpecialization
public import CatLib.FusionCategory.Frobenius.LimitAbsolute
public import Mathlib.Algebra.Algebra.Pi

/-! # Limits of bounded recoupling matrices

Take any family of changes of vertex bases. No bound on the changes
themselves is required. If each entry of the transformed associator
and its inverse stays bounded along the ultrafilter, one gauge over
the limit field accounts for all the limiting entries at once.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.UltraLimit
open Filter ValuedDescent IsLocalRing FusionMultiplicity FusionMultiplicity.Rules
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} {k ι : Type} [Field k] (U : Ultrafilter ι)
    (w : AbsoluteValue k ℝ≥0)

/-- The residue of a bounded family of coordinates. -/
def Specializes (x : ι → k) (y : FieldLimit U w) : Prop :=
  ∃ a : B U w, quotient U x = a.val ∧ residue (B U w) a = y

theorem Specializes.tendsto {w : AbsoluteValue k ℝ≥0} (hw : IsNonarchimedean w)
    {x : ι → k} {y : FieldLimit U w} (h : Specializes U w x y) :
    Tendsto (w ∘ x) U (nhds (absolute U hw y)) := by
  obtain ⟨a,ha,rfl⟩ := h
  exact tendsto_residue U hw a ha

theorem gauge_family (g : ι → N.VertexGauge k) :
    ∃ u : N.VertexGauge (ι → k), ∀ i, mapGauge (Pi.evalRingHom (fun _ : ι => k) i) u = g i := by
  let φ : N.GaugeAlgebra k →ₐ[k] (ι → k) := AlgHom.pi fun i => gaugeSpecialize k (g i)
  obtain ⟨u, hu⟩ := (N.gaugeAlgebraEquiv k (ι → k)).symm.surjective φ
  refine ⟨u,fun i => (N.gaugeAlgebraEquiv k k).symm.injective ?_⟩
  have h := gaugeSpecialize_map k u (Pi.evalAlgHom k (fun _ : ι => k) i)
  change gaugeSpecialize k u = φ at hu
  rw [hu] at h
  exact h.symm

variable [IsAlgClosed k] [CharZero k]

theorem limit_gauge (P : N.RigidForm k) (g : ι → N.VertexGauge k)
    (hf : ∀ a b c d x y, ∃ C, ∀ᶠ i in U, w ((g i • P.data).F a b c d x y) ≤ C)
    (hg : ∀ a b c d x y, ∃ C, ∀ᶠ i in U, w ((g i • P.data).G a b c d x y) ≤ C) :
    ∃ u : N.VertexGauge (FieldLimit U w),
      (∀ a b c d x y, Specializes U w (fun i => (g i • P.data).F a b c d x y)
        ((u • P.data.map (incl U w)).F a b c d x y)) ∧
      (∀ a b c d x y, Specializes U w (fun i => (g i • P.data).G a b c d x y)
        ((u • P.data.map (incl U w)).G a b c d x y)) := by
  let : IsAlgClosed (Ultra U k) := ValuedDescent.closed U
  obtain ⟨v, hv⟩ := gauge_family g
  let A := v • P.data.map (Pi.constRingHom ι k)
  have he (i : ι) : A.map (Pi.evalRingHom (fun _ : ι => k) i) = g i • P.data := by
    rw [show A = v • _ from rfl, Recoupling.map_smul, hv]
    rfl
  let D := A.map (quotient U)
  have ef (a b c d x y) : D.F a b c d x y = quotient U (fun i => (g i • P.data).F a b c d x y) := by
    change quotient U (A.F a b c d x y) = _
    exact congrArg (quotient U) (funext fun i => congrArg (fun R : N.Recoupling k =>
      R.F a b c d x y) (he i))
  have eg (a b c d x y) : D.G a b c d x y = quotient U (fun i => (g i • P.data).G a b c d x y) := by
    change quotient U (A.G a b c d x y) = _
    exact congrArg (quotient U) (funext fun i => congrArg (fun R : N.Recoupling k =>
      R.G a b c d x y) (he i))
  let W := boundedRing U w
  let T : Subalgebra ℤ (Ultra U k) :=
    { W.toSubring with
      algebraMap_mem' := fun z => by
        change (z : Ultra U k) ∈ W
        rw [← map_intCast (base (K := k) U)]
        exact bounded_base U w _ }
  let Q : N.Recoupling (B U w) := D.restrict T
    (fun a b c d x y => by rw [ef]; exact (bounded_iff U w _).mpr (hf a b c d x y))
    (fun a b c d x y => by rw [eg]; exact (bounded_iff U w _).mpr (hg a b c d x y))
  have ho : Q.map W.subtype ∈ MulAction.orbit (N.VertexGauge (Ultra U k))
      (P.data.map (W.subtype.comp (const U w))) := by
    refine ⟨mapGauge (quotient U) v, ?_⟩
    change _ = D
    unfold D A
    rw [Recoupling.map_smul]
    rfl
  obtain ⟨u,hu⟩ := valuation_specialization W (const U w) P Q ho
  refine ⟨u,?_,?_⟩
  · intro a b c d x y
    exact ⟨Q.F a b c d x y, (ef a b c d x y).symm,
      congrArg (fun R : N.Recoupling (FieldLimit U w) => R.F a b c d x y) hu.symm⟩
  · intro a b c d x y
    exact ⟨Q.G a b c d x y, (eg a b c d x y).symm,
      congrArg (fun R : N.Recoupling (FieldLimit U w) => R.G a b c d x y) hu.symm⟩

end CatLib.Frobenius.UltraLimit
