/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:56:38 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.Inertia

/-! # Scalar operators on cosets in a projective coinduction

For a scalar action of the normal subgroup, every element of that
subgroup acts by a scalar on each coset. A nonzero homogeneous
self-intertwiner forces the scalars on the corresponding cosets to
coincide. This identifies the kernel of the inertia permutation action.
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveRep.Clifford
open Module Subgroup
set_option maxHeartbeats 800000
attribute [local instance] commutantRing

variable {k G M : Type*} [Field k] [Group G] [AddCommGroup M] [Module k M]
    {A : Subgroup G} [A.Normal] {ψ : G → G → kˣ} {ρ : A → End k M}
    {hc : IsActionGroupoidCocycle (1 : G →* Equiv.Perm Unit) (fun _ => ψ)}

local notation "W" => coinduced ψ ρ
local notation "π" => QuotientGroup.mk' A
local notation "R" => coinducedShift ρ hc
local notation "B" => commutant (coinducedShift ρ hc)

theorem cut_eq_of_value {x : G} {f g : W} (h : f.val x = g.val x) :
    cut (π x) f = cut (π x) g := by
  ext y
  rw [cut_apply, cut_apply]
  split
  next e =>
    let a : A := ⟨y * x⁻¹, (QuotientGroup.eq_one_iff _).mp
      (show π (y * x⁻¹) = 1 by rw [map_mul, map_inv, e, mul_inv_cancel])⟩
    have ha := congrArg (ρ a) h
    rw [f.property, g.property, show (a : G) * x = y from inv_mul_cancel_right y x] at ha
    exact smul_right_injective _ (ψ _ _).ne_zero ha
  rfl

variable (ρ hc) in
/-- A restricted action by scalars is still diagonal after coinduction. -/
theorem scalar_at (h : ∀ a, ∃ c : k, ρ a = c • 1) (a : A) (x : G) :
    ∃ c : k, ∀ f : W, (R a f).val x = c • f.val x := by
  let b : A := ⟨x * a * x⁻¹, Subgroup.Normal.conj_mem inferInstance _ a.property x⟩
  obtain ⟨c, e⟩ := h b
  refine ⟨(ψ x a : k) * (ψ b x : k)⁻¹ * c, fun f => ?_⟩
  have t := f.property b x
  rw [e, LinearMap.smul_apply, End.one_apply, show (b : G) * x = x * a from
    inv_mul_cancel_right _ _] at t
  change (ψ x a : k) • f.val (x * a) = _
  rw [mul_smul, t, ← mul_smul, inv_mul_cancel_right₀ (ψ _ _).ne_zero]

omit [A.Normal] in
theorem nonzero_value {T : B} (ne : T ≠ 0) (x : G) :
    ∃ f : W, (T.val f).val x ≠ 0 := by
  by_contra! h
  apply ne
  apply Subtype.ext
  ext f y
  have z := h (R (x⁻¹*y) f)
  rw [← mem_commutant.mp T.property] at z
  change (ψ x (x⁻¹*y) : k) • (T.val f).val (x * (x⁻¹*y)) = 0 at z
  rw [mul_inv_cancel_left] at z
  exact (smul_eq_zero.mp z).resolve_left (ψ _ _).ne_zero

theorem scalar_of_grade {x y : G} {T : B} (ne : T ≠ 0)
    (hg : grade (π x * (π y)⁻¹) T) {a : G} {c : k}
    (hy : ∀ f : W, (R a f).val y = c • f.val y)
    (hx : ∃ d : k, ∀ f : W, (R a f).val x = d • f.val x) :
    ∀ f : W, (R a f).val x = c • f.val x := by
  obtain ⟨d, hd⟩ := hx
  obtain ⟨f,hf⟩ := nonzero_value ne x
  have e : cut (π x) (T.val (R a f)) = cut (π x) (T.val (c • f)) := by
    rw [hg, hg, mul_inv_rev, inv_inv, inv_mul_cancel_right]
    exact congrArg T.val (cut_eq_of_value (hy f))
  rw [← mem_commutant.mp T.property, map_smul] at e
  have t := congrArg (fun g : W => g.val x) e
  simp only [cut_apply, ite_true, hd] at t
  have eq := smul_left_injective k hf (show d • (T.val f).val x = c • (T.val f).val x from t)
  exact eq ▸ hd

variable {J : Subgroup G}
    (h : ∀ a, ∃ c : k, ρ a = c • 1)
    (support : ∀ z ∈ J, ∃ T : commutant (coinducedShift ρ hc),
      grade (QuotientGroup.mk' A z) T ∧ T ≠ 0)

include h support in
/-- If the inertia permutation fixes a coset, shifts commute on that coset. -/
theorem commute_at (a : A) (z x : G) (m : x*z*x⁻¹ ∈ J) (f : W) :
    (R z (R a f)).val x = (R a (R z f)).val x := by
  obtain ⟨c, hx⟩ := scalar_at ρ hc h a x
  obtain ⟨T, hg, ne⟩ := support _ m
  rw [map_mul, map_inv] at hg
  have same := scalar_of_grade ne hg hx (scalar_at ρ hc h a (x*z))
  rw [hx]
  change (ψ x z : k) • (R a f).val (x*z) = c • (ψ x z : k) • f.val (x*z)
  rw [same, smul_comm]

variable [Nontrivial (coinduced ψ ρ)]

include h support in
/-- The permutation kernel centralizes the entire normal subgroup.
Simplicity makes the twisted algebra action faithful. -/
theorem core_le_centralizer [Finite G] (hs : IsSimpleRing (TwistedActionAlgebra.algebra _ _ hc)) :
    J.normalCore ≤ centralizer (A : Set G) := by
  intro z hz
  apply mem_centralizer_iff.mpr
  intro t ht
  let a : A := ⟨t, ht⟩
  have e : R z * R t = R t * R z := by
    ext f x
    exact commute_at h support a z x (hz x) f
  let := Fintype.ofFinite G
  let b := TwistedActionAlgebra.basis _ _ hc
  have action (x : G) : coinducedAction ρ hc (b ((), x)) = R x := by
    dsimp only [b]
    rw [coinducedAction, TwistedActionAlgebra.lift_basis]
  have prod (x y : G) : b ((),x) * b ((),y) = (ψ x y : k) • b ((),x*y) := by
    simpa using TwistedActionAlgebra.basis_mul _ _ hc ((),x) ((),y)
  have eq : b ((),z) * b ((),t) = b ((),t) * b ((),z) := by
    apply RingHom.injective (coinducedAction ρ hc).toRingHom
    change coinducedAction ρ hc _ = coinducedAction ρ hc _
    rw [map_mul, map_mul, action, action, e]
  rw [prod, prod] at eq
  by_contra ne
  have ev := congrArg (fun v => b.repr v ((),z*t)) eq
  simp [Ne.symm ne] at ev

include h support in
/-- An element in both inertia and the centralizer commutes even
before passing from the twisted algebra to the group. -/
theorem symmetric_on_inertia (z : G) (hz : z ∈ centralizer (A : Set G)) (m : z ∈ J)
    (a : A) : ψ z a = ψ a z := by
  obtain ⟨f, hf⟩ := nonzero_value (ρ := ρ) (hc := hc) (T := 1) one_ne_zero (z*a)
  change f.val (z*a) ≠ 0 at hf
  have eq := commute_at h support a z 1 (by simpa using m) f
  rw [shift_one, shift_one] at eq
  change (ψ z a : k) • f.val (z*a) = (ψ a z : k) • f.val (a*z) at eq
  rw [mem_centralizer_iff.mp hz _ a.property] at eq
  exact Units.ext (smul_left_injective k hf eq)

end CatLib.ProjectiveRep.Clifford
