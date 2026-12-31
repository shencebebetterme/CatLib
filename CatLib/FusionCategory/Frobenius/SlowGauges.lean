/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 16:53:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SlowIterates
public import CatLib.FusionCategory.Frobenius.LimitGauge

/-! # Specializing a sequence of slowly growing recouplings -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open Filter ValuedDescent IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open FusionMultiplicity FusionMultiplicity.Rules
variable {f g : ℕ → ℂ} {a b : k}

theorem Reduces.unique (h : Reduces f a) (l : Reduces f b) : a = b := by
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨y,hy,rfl⟩ := l
  exact congrArg _ (Subtype.ext (hx.symm.trans hy))

theorem Reduces.add (h : Reduces f a) (l : Reduces g b) :
    Reduces (fun n => f n + g n) (a + b) := by
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨y,hy,rfl⟩ := l
  refine ⟨x+y,?_,map_add _ _ _⟩
  exact (map_add (quotient U) f g).trans (congrArg₂ (·+·) hx hy)

theorem Reduces.mul (h : Reduces f a) (l : Reduces g b) :
    Reduces (fun n => f n * g n) (a * b) := by
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨y,hy,rfl⟩ := l
  refine ⟨x*y,?_,map_mul _ _ _⟩
  exact (map_mul (quotient U) f g).trans (congrArg₂ (·*·) hx hy)

theorem Reduces.const (c : ℂ) : Reduces (fun _ => c) (incl c) :=
  ⟨insert c,rfl,rfl⟩

theorem Reduces.sum {J : Type} [Fintype J] {f : ℕ → J → ℂ} {x : J → k}
    (h : ∀ j, Reduces (fun n => f n j) (x j)) :
    Reduces (fun n => ∑ j, f n j) (∑ j, x j) := by
  choose y a b using h
  refine ⟨∑ j, y j,?_,by simp only [map_sum,b]⟩
  change _ = ring.subtype (∑ j, y j)
  rw [show (fun n => ∑ j, f n j) = ∑ j, (fun n => f n j) from
    funext fun n => by rw [Finset.sum_apply],map_sum,map_sum]
  exact Finset.sum_congr rfl fun j _ => a j

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} (P : N.RigidForm ℂ) (u : ℕ → N.VertexGauge ℂ)

/-- Reduction retains the full gauge orbit. The changes of basis may grow
arbitrarily fast, provided that the two recoupling matrices grow slowly. -/
theorem reduce_gauge
    (hf : ∀ a b c d x y, (fun i => (u i • P.data).F a b c d x y) ∈ sequences)
    (hg : ∀ a b c d x y, (fun i => (u i • P.data).G a b c d x y) ∈ sequences) :
    ∃ v : N.VertexGauge k,
      (∀ a b c d x y, Reduces (fun i => (u i • P.data).F a b c d x y)
        ((v • P.data.map incl).F a b c d x y)) ∧
      (∀ a b c d x y, Reduces (fun i => (u i • P.data).G a b c d x y)
        ((v • P.data.map incl).G a b c d x y)) := by
  have : IsAlgClosed K := ValuedDescent.closed U
  obtain ⟨w,hw⟩ := UltraLimit.gauge_family u
  let A := w • P.data.map (Pi.constRingHom ℕ ℂ)
  have he (i : ℕ) : A.map (Pi.evalRingHom (fun _ : ℕ => ℂ) i) = u i • P.data := by
    unfold A
    rw [Recoupling.map_smul,hw]
    rfl
  let D := A.map (quotient U)
  have ef (a b c d x y) : D.F a b c d x y = quotient U (fun i => (u i • P.data).F a b c d x y) :=
    congrArg (quotient U) (funext fun i =>
      congrArg (fun R : N.Recoupling ℂ => R.F a b c d x y) (he i))
  have eg (a b c d x y) : D.G a b c d x y = quotient U (fun i => (u i • P.data).G a b c d x y) :=
    congrArg (quotient U) (funext fun i =>
      congrArg (fun R : N.Recoupling ℂ => R.G a b c d x y) (he i))
  let T : Subalgebra ℤ K :=
    { ring.toSubring with
      algebraMap_mem' := fun z => by
        change (z : K) ∈ ring
        rw [← map_intCast (base (K := ℂ) U)]
        exact constant _ }
  let Q : N.Recoupling B := D.restrict T
    (fun a b c d x y => by rw [ef]; exact hf a b c d x y)
    (fun a b c d x y => by rw [eg]; exact hg a b c d x y)
  obtain ⟨v,hv⟩ := valuation_specialization ring insert P Q
    ⟨mapGauge (quotient U) w, by
      change _ = D
      unfold D A
      rw [Recoupling.map_smul]
      rfl⟩
  refine ⟨v,?_,?_⟩
  · intro a b c d x y
    exact ⟨Q.F a b c d x y,(ef a b c d x y).symm,
      congrArg (fun R : N.Recoupling k => R.F a b c d x y) hv.symm⟩
  · intro a b c d x y
    exact ⟨Q.G a b c d x y,(eg a b c d x y).symm,
      congrArg (fun R : N.Recoupling k => R.G a b c d x y) hv.symm⟩

end CatLib.Frobenius.Growth
