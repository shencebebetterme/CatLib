/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:29:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.InvariantProjections

/-! # Sections in a sequence of fundamental groups

A geometric section defines a crossed homomorphism to the fiber group.
Only the geometric sequence is required to split. Arithmetic Frobenius
need not preserve the section.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module adicCocycles
set_option backward.isDefEq.respectTransparency false

variable {M B Q V K : Type} [Group M] [Group B] [Group Q]
  [TopologicalSpace M] [TopologicalSpace B] [TopologicalSpace Q]
  [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K}
  {i : M →* B} {q : B →* Q} {α : Representation ℂ B V}

/-- A split exact sequence of topological groups with specified section. -/
structure FiberGroup (i : M →* B) (q : B →* Q) extends NormalInclusion i where
  quotient : Continuous q
  lift : Q →* B
  lift_continuous : Continuous lift
  right : ∀ b, q (lift b) = b
  exact : ∀ b, q b = 1 ↔ ∃ m, i m = b

namespace FiberGroup

variable (S : FiberGroup i q)

include S in
theorem surjective : Function.Surjective q := fun x => ⟨S.lift x,S.right x⟩

include S in
theorem kill (m : M) : q (i m) = 1 := (S.exact _).mpr ⟨m,rfl⟩

theorem diff (b : B) : ∃ m, i m = b * (S.lift (q b))⁻¹ :=
  (S.exact _).mp (by rw [map_mul,map_inv,S.right,mul_inv_cancel])

def left (b : B) : M := (S.diff b).choose

theorem left_spec (b : B) : i (S.left b) = b * (S.lift (q b))⁻¹ :=
  (S.diff b).choose_spec

theorem left_incl (m : M) : S.left (i m) = m := by
  apply S.injective
  rw [left_spec,S.kill,map_one,inv_one,mul_one]

theorem left_mul (a b : B) : S.left (a*b) =
    S.action a (S.left b) * S.left a := by
  apply S.injective
  rw [map_mul,S.conjugate,left_spec,left_spec,left_spec,map_mul,map_mul,mul_inv_rev]
  group

variable [CompactSpace M] [T2Space B] [IsTopologicalGroup B]

theorem left_continuous : Continuous S.left := by
  rw [(S.continuous.isClosedEmbedding S.injective).isInducing.continuous_iff]
  simp only [Function.comp_def,S.left_spec]
  exact continuous_id.mul (S.lift_continuous.comp S.quotient).inv

end FiberGroup

namespace NormalInclusion

variable (N : NormalInclusion i)

include N in
theorem projections (h : InvariantProjections α) :
    ∃ P : End ℂ V, (∀ v, P v ∈ (pull α i).invariants) ∧
      (∀ v ∈ (pull α i).invariants, P v = v) ∧
      ∀ b v, P (α b v) = α b (P v) := by
  obtain ⟨P,m,f,e⟩ := h i.range N.normal
  refine ⟨P,fun v x => m v ⟨_,x,rfl⟩,fun v hv => f v ?_,e⟩
  rintro ⟨_,x,rfl⟩
  exact hv x

theorem inner (m : M) (n : M) : N.action (i m) n = m * n * m⁻¹ := by
  apply N.injective
  rw [N.conjugate,map_mul,map_mul,map_inv]

variable [CompactSpace M] [T2Space B] [IsTopologicalGroup B]

/-- Inner conjugation changes a cocycle by a specified coboundary. -/
theorem inner_change (c : PlaceContinuous κ (pull α i)) (m : M)
    (z : adicCocycles κ (pull α i)) :
    (N.coefficients α).z1 κ (i m) z - z = delta c (eval m z) := by
  apply adicCocycles.ext
  intro n
  change α (i m) (eval (N.action (i m)⁻¹ n) z) - eval n z =
    pull α i n (eval m z) - eval m z
  rw [← map_inv,N.inner]
  have e := law z m (m⁻¹ * n * m⁻¹⁻¹)
  rw [inv_inv,mul_assoc m⁻¹,mul_inv_cancel_left,law] at e
  rw [inv_inv,mul_assoc]
  exact sub_eq_sub_iff_add_eq_add.mpr e.symm

theorem inner_trivial (c : PlaceContinuous κ (pull α i)) (m : M)
    (x : adicH1 κ (pull α i)) : (N.coefficients α).h1 c (i m) x = x := by
  obtain ⟨z,rfl⟩ := onto x
  rw [CoefficientAction.h1_class,← sub_eq_zero,← map_sub,exact_class c]
  exact ⟨_,(N.inner_change c m z).symm⟩

end NormalInclusion

end CatLib.Frobenius.External.Companion
