/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 01:04:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RegularTwist
public import CatLib.FusionCategory.Frobenius.VectorPlace
import CatLib.FusionCategory.Frobenius.ForwardTraceField
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! # Weight zero from the local factor on a finite cover

The order of the finite group kills the permutation of the cosets of
inertia. After taking that power, each eigenvector of Frobenius lifts
by evaluation to an eigenvector in the inertia invariants of the regular
twist. A bound on that local factor and finite determinant give purity.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {G F V L : Type} [Group G] [Group F] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [NormedField L] {ρ : Representation ℂ G V} {g h : G}

theorem PureAt.conj (a : PureAt ρ g) (e : IsConj g h) : PureAt ρ h := by
  have p : (ρ g).charpoly = (ρ h).charpoly := by
    apply charpoly_of_powers
    intro n
    rw [← map_pow,← map_pow]
    exact character_conj ρ (e.pow n)
  unfold PureAt
  rwa [← p]

omit [FiniteDimensional ℂ V] in
theorem determinantFinite.det_norm (a : determinantFinite ρ) (g : G) :
    ‖LinearMap.det (ρ g)‖ = 1 := by
  let t := (LinearMap.det.comp ρ).toHomUnits
  have : Finite t.range := by
    have hr : (t.range : Set ℂˣ).Finite := by
      apply Set.Finite.of_finite_image (f := Units.val) _ Units.val_injective.injOn
      apply a.subset
      rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨x,rfl⟩
    exact hr.to_subtype
  apply IsOfFinOrder.norm_eq_one
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨Nat.card t.range,Nat.card_pos,?_⟩
  exact congrArg (fun u : t.range => u.val.val) (pow_card_eq_one' (x := t.rangeRestrict g))

private theorem prod_bound {S : Multiset ℂ} (h : ∀ z ∈ S, ‖z‖ ≤ 1) : ‖S.prod‖ ≤ 1 := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg a)
      (ih fun z hz => h z (Multiset.mem_cons_of_mem hz))).trans (h a (Multiset.mem_cons_self ..))

theorem PureAt.of_bound (d : determinantFinite ρ)
    (h : ∀ z ∈ (ρ g).charpoly.roots, ‖z‖ ≤ 1) : PureAt ρ g := by
  classical
  intro z hz
  refine le_antisymm (h _ hz) ?_
  have a := d.det_norm g
  rw [End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _),
    ← Multiset.cons_erase hz,Multiset.prod_cons,norm_mul] at a
  exact a.ge.trans (mul_le_of_le_one_right (norm_nonneg z)
    (prod_bound fun x hx => h x (Multiset.mem_of_mem_erase hx)))

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

namespace matrixPlace

variable (κ : ℂ ≃+* L) (I : Subgroup G)
  {k : ℕ} (b : Matrix (Fin (finrank ℂ V)) (Fin k) L) (M : Matrix (Fin k) (Fin k) L)
  (range : ∀ y, y ∈ Set.range b.mulVec ↔ ∀ a ∈ I, matrixPlace V κ (ρ a) *ᵥ y = y)
  (inter : matrixPlace V κ (ρ h) * b = b * M)
  (same : h⁻¹ * g ∈ I)

include range in
theorem fixed_iff (u : V) : u ∈ (pull ρ I.subtype).invariants ↔
    vectorPlace V κ u ∈ Set.range b.mulVec := by
  rw [range,Representation.mem_invariants]
  constructor
  · intro e a ha
    rw [← vectorPlace_apply]
    exact congrArg _ (e ⟨a,ha⟩)
  intro e a
  apply (vectorPlace V κ).injective
  exact (vectorPlace_apply κ (ρ a.val) u).trans (e _ a.property)

include range inter same in
theorem inertia_power (n : ℕ) (x : Fin k → L) :
    matrixPlace V κ (ρ (g^n)) *ᵥ (b *ᵥ x) = b *ᵥ ((M^n) *ᵥ x) := by
  have act (z : Fin k → L) :
      matrixPlace V κ (ρ g) *ᵥ (b *ᵥ z) = b *ᵥ (M *ᵥ z) := by
    have eq := (range _).mp ⟨z,rfl⟩ _ same
    calc
      _ = matrixPlace V κ (ρ h) *ᵥ
          (matrixPlace V κ (ρ (h⁻¹ * g)) *ᵥ (b *ᵥ z)) := by
        rw [mulVec_mulVec (b *ᵥ z),← map_mul,← map_mul,mul_inv_cancel_left]
      _ = _ := by rw [eq,mulVec_mulVec,inter,mulVec_mulVec]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',map_mul,map_mul,← mulVec_mulVec,ih,act,← mulVec_mulVec x]

theorem bound_power [IsAlgClosed L] {n : ℕ} (hn : 0 < n)
    (bd : ∀ w ∈ M.charpoly.roots, ‖κ.symm w‖ ≤ 1) {z : ℂ} {x : Fin k → L}
    (hx : x ≠ 0) (e : (M^n) *ᵥ x = κ (z^n) • x) : ‖z‖ ≤ 1 := by
  have ev : End.HasEigenvector (toLin' (M^n)) (κ (z^n)) x :=
    ⟨End.mem_eigenspace_iff.mpr e,hx⟩
  have h := End.hasEigenvalue_iff_mem_spectrum.mp (End.hasEigenvalue_of_hasEigenvector ev)
  rw [toLin'_pow,spectrum.map_pow_of_pos _ hn] at h
  obtain ⟨y,hy,ey⟩ := h
  rw [End.mem_spectrum_iff_isRoot_charpoly,charpoly_toLin',
    ← Polynomial.mem_roots M.charpoly_monic.ne_zero] at hy
  apply (pow_le_pow_iff_left₀ (norm_nonneg z) zero_le_one hn.ne').mp
  rw [← norm_pow,← κ.symm_apply_apply (z^n),← ey,map_pow,norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (bd _ hy) _

end matrixPlace

namespace regularTwist

variable [Finite F] [IsAlgClosed L] (κ : ℂ ≃+* L) (f : G →* F)
  (I : Subgroup G)

omit [FiniteDimensional ℂ V] [Finite F] in
private theorem lift_vector (kill : ∀ a ∈ I, f a = 1 → ρ a = 1)
    {z : ℂ} {v : V} (hv : End.HasEigenvector (ρ g) z v) :
    ∃ u : fixed f ρ I, u.val ≠ 0 ∧
      (regularTwist f ρ (g ^ Nat.card F) u.val ∈ fixed f ρ I →
        regularTwist f ρ (g ^ Nat.card F) u.val = (z ^ Nat.card F) • u.val) := by
  obtain ⟨u,e⟩ := (evaluation_onto f ρ I).mpr kill (fun _ => v)
  have ev (a : F ⧸ I.map f) : u.val a.out = v := congrFun e a
  refine ⟨u,fun h => hv.2 ((ev (1 : F)).symm.trans (congrFun h _)),fun m => ?_⟩
  have t : (⟨_,m⟩ : fixed f ρ I) = (z ^ Nat.card F) • u := by
    apply injective
    funext a
    change ρ (g ^ Nat.card F) (u.val (a.out * f (g ^ Nat.card F))) =
      (z ^ Nat.card F) • u.val a.out
    rw [map_pow f,pow_card_eq_one',mul_one,ev,map_pow,hv.pow_apply]
  exact congrArg Subtype.val t

/-- The norm bound on the local factor controls the *whole* spectrum
of a Frobenius lift, which may differ by inertia from the chosen one. -/
theorem weight_bound (kill : ∀ a ∈ I, f a = 1 → ρ a = 1)
    (same : h⁻¹ * g ∈ I) {k : ℕ}
    (b : Matrix (Fin (finrank ℂ (F → V))) (Fin k) L) (M : Matrix (Fin k) (Fin k) L)
    (inj : Function.Injective b.mulVec)
    (range : ∀ y, y ∈ Set.range b.mulVec ↔
      ∀ a ∈ I, matrixPlace (F → V) κ (regularTwist f ρ a) *ᵥ y = y)
    (inter : matrixPlace (F → V) κ (regularTwist f ρ h) * b = b * M)
    (bound : ∀ w ∈ M.charpoly.roots, ‖κ.symm w‖ ≤ 1) :
    ∀ z ∈ (ρ g).charpoly.roots, ‖z‖ ≤ 1 := by
  intro z hz
  rw [Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
    ← End.hasEigenvalue_iff_isRoot_charpoly] at hz
  obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
  obtain ⟨u,ne,act⟩ := lift_vector f I kill hv
  have mem := matrixPlace.fixed_iff κ I b range
  obtain ⟨x,hx⟩ := (mem _).mp u.property
  have nz : x ≠ 0 := by
    intro e
    apply ne
    apply (vectorPlace (F → V) κ).injective
    rw [← hx,e,mulVec_zero,map_zero]
  let n := Nat.card F
  have a : vectorPlace (F → V) κ (regularTwist f ρ (g^n) u.val) = b *ᵥ ((M^n) *ᵥ x) := by
    rw [vectorPlace_apply,← hx,matrixPlace.inertia_power κ I b M range inter same]
  have m := (mem _).mpr ⟨_,a.symm⟩
  apply matrixPlace.bound_power κ M (n := n) Nat.card_pos bound nz
  apply inj
  rw [← a,act m,map_smulₛₗ,← hx,mulVec_smul]
  rfl

end regularTwist

end CatLib.Frobenius.External.Companion
