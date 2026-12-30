/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 04:33:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrderedQuotient
public import CatLib.FusionCategory.Frobenius.AffineComparison
public import CatLib.FusionCategory.Frobenius.MarkedFrobenius
public import CatLib.FusionCategory.Frobenius.DiskProduct

/-! # Ramification from commuting disk twists

An inertia element can permute equal-colored roots. Its factorial
power fixes the labels. On such elements one needs a geometric
description by commuting twists only on the ordered cover.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open ArtinBraid ColoredBraid Sphere ColoredCoordinates
open Affine.NormalExtension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem inertia_power {R : Type} [CommRing R] {P : Affine.NormalExtension R}
    {D : R} {g : P.G} (h : g ∈ P.valuationInertia D) (m : ℕ) :
    g^m ∈ P.valuationInertia D := by
  obtain ⟨L,F,y,v,σ,nz,d,a,k⟩ := h
  refine ⟨L,F,y,v,σ^m,nz,?_,?_,?_⟩
  · intro x
    induction m with
    | zero => rw [pow_zero]; rfl
    | succ m ih => rw [pow_succ',RingAut.mul_apply,d,ih]
  · intro x hx
    induction m generalizing x with
    | zero => simp
    | succ m ih =>
      rw [pow_succ,RingAut.mul_apply,← sub_add_sub_cancel ((σ^m) (σ x)) (σ x) x]
      exact (v.valuation.map_add _ _).trans_lt (max_lt (ih (σ x) ((d x).mpr hx)) (a _ hx))
  · intro s
    induction m with
    | zero => rw [pow_zero,pow_zero,one_smul]; rfl
    | succ m ih => rw [pow_succ',pow_succ',mul_smul,k,ih,RingAut.mul_apply]

variable {I : Type*} {n r e t : ℕ} {w : Fin n → I}
  {M : MarkedFrobenius (twists (stabilizer w)) r t}

/-- Limits of products of disk twists taken at commuting factors. -/
def diskProducts (w : Fin n → I) (t : ℕ) : Set (primeCompletion (stabilizer w) t) :=
  closure (mark (stabilizer w) t '' {x | Disk.TwistProduct x.val})

theorem marked_period {B : Type} [Group B] (m : ℕ)
    (f : stabilizer w →* B) (kill : ∀ g ∈ twists (stabilizer w), f (g^m) = 1)
    (x : stabilizer w) (h : Disk.TwistProduct x.val) : f (x^m) = 1 := by
  induction x using Subtype.rec with
  | mk x hx =>
    change Disk.TwistProduct x at h
    induction h with
    | disk h => exact kill _ h
    | inv h ih =>
      have a := (h.colored w).property
      change f ((⟨_,a⟩ : stabilizer w)⁻¹ ^ m) = 1
      rw [inv_pow,map_inv,inv_eq_one]
      exact ih a
    | mul h k c ih jh =>
      let a := h.colored w
      let b := k.colored w
      have e : Commute a b := Subtype.ext c.eq
      change f ((a*b)^m) = 1
      rw [e.mul_pow,map_mul,show f (a^m) = 1 from ih a.property,
        show f (b^m) = 1 from jh b.property,one_mul]

theorem diskProducts_period (M : MarkedFrobenius (twists (stabilizer w)) r t)
    {x : primeCompletion (stabilizer w) t} (h : x ∈ diskProducts w t) :
    M.projection (x^r) = 1 := by
  have c : IsClosed {z | M.projection (z ^ r) = 1} :=
    isClosed_eq (M.continuous.comp (continuous_id.pow r)) continuous_const
  apply closure_minimal _ c h
  rintro _ ⟨y,hy,rfl⟩
  change M.projection (mark _ t y ^ r) = 1
  rw [← map_pow]
  exact marked_period r (M.projection.comp (mark _ t))
    (fun a ha => by rw [MonoidHom.comp_apply,map_pow]; exact M.kernel.kill _ ⟨a,ha,rfl⟩) _ hy

variable {k : Type} [Field k] [Finite k] {P : Affine.NormalExtension (Base w k)}
  {C : Constants P k} {Y : RootFrame P}
  {H : Affine.NormalExtension.Comparison C (divisor w k) (frobeniusPower M.openAction e)}
  {A : M.OpenAction e} {U : M.QuotientAction e}

/-- The local comparison needed for finite ramification. It involves only
the geometric map, and only inertia that fixes the order of the roots. -/
def OrderedInertia (Y : RootFrame P)
    (H : Affine.NormalExtension.Comparison C (divisor w k) (frobeniusPower M.openAction e)) :
    Prop :=
  ∀ x : C.degree.ker, x.val ∈ P.valuationInertia (divisor w k) → Y.perm x.val = 1 →
    H.map x ∈ diskProducts w t

theorem OrderedInertia.orders (h : OrderedInertia (M := M) (e := e) Y H)
    (A : M.OpenAction e) (U : M.QuotientAction e) :
    P.Orders (divisor w k) ((M.push A U).comp (H.arithmetic A)) (n.factorial*r) := by
  intro b hb
  have hv := inertia_power hb n.factorial
  let x : C.degree.ker := ⟨b^n.factorial,C.valuation_inertia _ hv⟩
  have p : Y.perm x.val = 1 := by
    change b ^ n.factorial ∈ Y.perm.ker
    rw [← Y.forget_range]
    exact Y.ordered_power b
  have kill := diskProducts_period M (h x hv p)
  rw [pow_mul,MonoidHom.comp_apply,map_pow,map_pow]
  change M.push A U (H.arithmetic A x.val) ^ r = _
  rw [H.kernel,(M.square A U).commute,← map_pow,← map_pow,kill,map_one]

theorem OrderedInertia.factor (h : OrderedInertia (M := M) (e := e) Y H)
    (A : M.OpenAction e) (U : M.QuotientAction e) :
    ∃ f : P.Bounded (divisor w k) (n.factorial*r) →* U.Total, Continuous f ∧
      ∀ g, f (P.bound _ _ (P.project _ g)) = M.push A U (H.arithmetic A g) := by
  obtain ⟨u,c,v⟩ := (H.unramified A).factor (H.continuous_arithmetic A)
  have a := h.orders A U
  let j := (M.push A U).comp u
  have p : P.Orders (divisor w k) (j.comp (P.project _)) (n.factorial*r) := by
    intro b hb
    change M.push A U (u (P.project _ _)) = _
    rw [v]
    exact a b hb
  obtain ⟨f,d,e⟩ := p.factor ((M.square A U).arith.comp c)
  exact ⟨f,d,fun g => (e _).trans (congrArg (M.push A U) (v g))⟩

end CatLib.Frobenius.External.Companion
