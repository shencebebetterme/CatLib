/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 04:17:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AffineDegree
public import CatLib.FusionCategory.Frobenius.FrobeniusExtension

/-! # Geometric comparison on a principal open

A comparison on geometric groups, compatible with Frobenius up to
conjugation, supplies the point classes on the target arithmetic
group. Any lift to an algebraic closure can be used for computing
the conjugacy class of an inertia element on a test curve.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace NormalExtension

variable {R k F L : Type} [CommRing R] [Field k] [Finite k] {P : NormalExtension R}

variable {D : R} {C : Constants P k} {B : Type} [Group B] [TopologicalSpace B]
  {φ : B ≃ₜ* B}

theorem Specialization.conjugate {K : Type} [Field K] [Field L] [Algebra K L]
    {π : P.G →* B} (u : P.Unramified D π) {x : R →+* K} (T : Specialization π x L)
    (nz : x D ≠ 0) (y : P.S →+* L) (above : ∀ r, y (algebraMap R _ r) = algebraMap K L (x r))
    {g : Gal(L/K)} {b : P.G} (act : ∀ s, y (b • s) = g (y s)) :
    IsConj (T.map g) (π b) := by
  obtain ⟨a,ha⟩ := P.transitive y T.point fun r => (above r).trans (T.above r).symm
  obtain ⟨c,e,hc⟩ := T.lift g
  have ne : T.point (algebraMap R _ D) ≠ 0 := by
    rw [T.above]
    exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr nz
  have r : π (c*a) = π (a*b) := u.eq ne fun s => by
    rw [mul_smul,mul_smul,hc,ha,ha,act]
  rw [map_mul,map_mul,e] at r
  exact (isConj_iff.mpr ⟨π a,by rw [← r,mul_inv_cancel_right]⟩).symm

/-- The comparison input concerns the geometric kernel and a single
Frobenius action on it. -/
structure Comparison (C : Constants P k) (D : R) (φ : B ≃ₜ* B) where
  map : C.degree.ker →* B
  cont : Continuous map
  inertia : ∀ x : C.degree.ker, x.val ∈ P.inertia D → map x = 1
  lift : P.G
  deg : C.degree lift = frobenius
  correction : B
  equivariant : ∀ x y : C.degree.ker, y.val = lift*x.val*lift⁻¹ →
    map y = correction * φ (map x) * correction⁻¹

namespace Comparison

variable [IsTopologicalGroup B] [T2Space B] [CompactSpace B] [TotallyDisconnectedSpace B]
  (H : Comparison C D φ) (A : ArithmeticAction φ)

theorem exists_map :
    ∃ π : P.G →* A.Total, Continuous π ∧ (∀ g, A.right (π g) = C.degree g) ∧
      π H.lift = A.embed H.correction * A.lift ∧
      ∀ x : C.degree.ker, π x.val = A.embed (H.map x) :=
  FrobeniusExtension.arithmetic A C.continuous_degree H.deg H.cont H.equivariant

def arithmetic : P.G →* A.Total := (H.exists_map A).choose

theorem continuous_arithmetic : Continuous (H.arithmetic A) := (H.exists_map A).choose_spec.1

theorem degree (g : P.G) : A.right (H.arithmetic A g) = C.degree g :=
  (H.exists_map A).choose_spec.2.1 g

theorem lift_eq : H.arithmetic A H.lift = A.embed H.correction * A.lift :=
  (H.exists_map A).choose_spec.2.2.1

theorem kernel (x : C.degree.ker) : H.arithmetic A x.val = A.embed (H.map x) :=
  (H.exists_map A).choose_spec.2.2.2 x

theorem unramified : P.Unramified D (H.arithmetic A) := by
  intro x hx
  let z : C.degree.ker := ⟨x,C.unramified D _ hx⟩
  exact (H.kernel A z).trans (by rw [H.inertia z hx,map_one])

theorem onto (h : Function.Surjective H.map) : Function.Surjective (H.arithmetic A) := by
  intro x
  obtain ⟨s,_,sec⟩ := FrobeniusExtension.section_of_lift C.continuous_degree H.deg
  let g := s (A.right x)
  have e : x * (H.arithmetic A g)⁻¹ ∈ A.right.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,H.degree,show C.degree g = A.right x from sec _,
      mul_inv_cancel]
  rw [A.ker_right] at e
  obtain ⟨b,hb⟩ := e
  obtain ⟨y,rfl⟩ := h b
  exact ⟨y.val*g,by rw [map_mul,H.kernel,hb,inv_mul_cancel_right]⟩

end Comparison
end NormalExtension
end CatLib.Frobenius.External.Companion.Affine
