/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 16:17:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.VerticalLifts
public import CatLib.FusionCategory.Frobenius.CoordinatePermutations

/-! # The geometric Galois action on the reduced coordinates -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Diagonal

open MvPolynomial Submodule

variable {n : ℕ} {k K R S : Type} [Field k] [Field K] [Algebra k K]
    [CommRing R] [CommRing S] {x : Fin n → K}

open Mixed IsLocalRing
variable {N G : Type} [Field N] [Algebra ℂ N] [Group G]
    {V : ValuationSubring ℂ} {W : ValuationSubring N} {z : Fin n → N}
    {φ : G →* RingAut N} {H : Subgroup (Equiv.Perm (Fin n))} {Δ : Subgroup G}

/-- A stable vertical valuation, with a specified identification of the
constant residue field and of each ordered coordinate. -/
structure SpecialFiber (V : ValuationSubring ℂ) (W : ValuationSubring N)
    (k : Type) [Field k] [Algebra k K] (x : Fin n → K) (H : Subgroup (Equiv.Perm (Fin n)))
    (Δ : Subgroup G) (φ : G →* RingAut N) (z : Fin n → N) where
  gauss : Gauss V W z
  st : Stable φ W.toSubring
  gal : Over (φ.comp Δ.subtype) (fixedField ℂ z)
  distinct : Distinct (φ.comp Δ.subtype) W
  constants : ∀ g a, φ g (algebraMap ℂ N a) = algebraMap ℂ N a
  acts : ∀ g, ∃ s : H, ∀ i, φ g (z i) = z (s.val i)
  full : ∀ s : H, ∃ g, ∀ i, φ g (z i) = z (s.val i)
  ordered : ∀ g, (∀ i, φ g (z i) = z i) → g ∈ Δ
  e : ResidueField V ≃+* k
  q : ResidueField W →+* K
  base : ∀ a, q (gauss.above.embed a) = algebraMap k K (e a)
  coords : ∀ i, q (atResidue gauss.vars i) = x i
  inj : Injective x

namespace SpecialFiber

variable (b : SpecialFiber V W k x H Δ φ z)

def ψ : W →+* K := b.q.comp (residue W)

theorem coeff (a : V) : b.ψ (b.gauss.above.i a) = algebraMap k K (b.e (residue V a)) := by
  rw [ψ,RingHom.comp_apply,← b.gauss.above.embed_spec,b.base]

theorem variable_eq (i) : b.ψ ⟨_,b.gauss.vars i⟩ = x i := b.coords i

include b in
theorem stable : Stable (φ.comp Δ.subtype) W.toSubring := fun g => b.st g.val

theorem fix (g : G) (a : V) :
    b.st.action g (b.gauss.above.i a) = b.gauss.above.i a :=
  Subtype.ext (b.constants _ _)

theorem acts_on (g : G) {i j} (h : φ g (z i) = z j) :
    b.ψ (b.st.action g ⟨_,b.gauss.vars i⟩) = x j :=
  (congrArg b.ψ (show b.st.action g ⟨_,b.gauss.vars i⟩ = (⟨_,b.gauss.vars j⟩ : W)
    from Subtype.ext h)).trans (b.variable_eq _)

theorem is_ordered {g : G} (h : ∀ i, b.ψ (b.st.action g ⟨_,b.gauss.vars i⟩) = x i) :
    g ∈ Δ := by
  obtain ⟨s,t⟩ := b.acts g
  apply b.ordered
  intro i
  rw [t,b.inj ((b.acts_on g (t i)).symm.trans (h i))]

theorem faithful {g : G} (h : ∀ u, b.ψ (b.st.action g u) = b.ψ u) : g = 1 := by
  have a : g ∈ Δ := b.is_ordered fun i => (h _).trans (b.variable_eq i)
  exact congrArg (fun u : Δ => u.val)
    (b.distinct.kill b.stable (q := b.q) (g := ⟨g,a⟩) h)

theorem unique {g h : G} (r : ∀ u, b.ψ (b.st.action g u) = b.ψ (b.st.action h u)) :
    g = h := by
  apply mul_inv_eq_one.mp
  apply b.faithful
  intro u
  rw [map_mul,RingAut.mul_apply,r,← RingAut.mul_apply,← map_mul,mul_inv_cancel,map_one,
    RingAut.one_apply]

variable [Finite G]

theorem lift (g : group k x H) :
    ∃ h, ∀ u : W, b.ψ (b.st.action h u) = g.val (b.ψ u) := by
  obtain ⟨s,hs⟩ := g.property
  obtain ⟨h,t⟩ := b.full s
  let r := b.ψ.comp (b.st.action h).toRingHom
  let u := g.val.toRingHom.comp b.ψ
  have c (a) : u (b.gauss.above.i a) = r (b.gauss.above.i a) := by
    change g.val (b.ψ _) = b.ψ (b.st.action h _)
    rw [b.fix,b.coeff,g.val.commutes]
  have v (i) : u ⟨_,b.gauss.vars i⟩ = r ⟨_,b.gauss.vars i⟩ := by
    change g.val (b.ψ _) = b.ψ (b.st.action h _)
    rw [b.variable_eq,hs,b.acts_on h (t i)]
  have ne (a : W) (e : W.valuation a.val = 1) : r a ≠ 0 := by
    have j : IsUnit a := (residue_ne_zero_iff_isUnit _).mp (fun f =>
      e.not_lt ((W.valuation_lt_one_iff _).mp ((residue_eq_zero_iff _).mp f)))
    exact (j.map r).ne_zero
  obtain ⟨d,a⟩ := b.gauss.match_lifts b.gal b.stable c v ne
  refine ⟨h*d.val,fun w => ?_⟩
  rw [map_mul,RingAut.mul_apply]
  exact a w

def map : group k x H →* G where
  toFun g := (b.lift g).choose
  map_one' := b.faithful ((b.lift 1).choose_spec)
  map_mul' g h := b.unique fun u => by
    rw [(b.lift _).choose_spec,map_mul,RingAut.mul_apply,(b.lift _).choose_spec,
      (b.lift _).choose_spec]
    rfl

theorem action (g : group k x H) (u : W) :
    b.ψ (b.st.action (b.map g) u) = g.val (b.ψ u) := (b.lift g).choose_spec u

variable [Algebra.IsAlgebraic (fixedField k x) K] [IsAlgClosed K]

theorem onto : Surjective b.map := by
  have c (a : k) : b.q ((b.gauss.above.embed.comp b.e.symm.toRingHom) a) = algebraMap k K a :=
    (b.base _).trans (congrArg (algebraMap k K) (b.e.apply_symm_apply a))
  let _ := b.q.toAlgebra
  have := algebraic_embedding b.q _ c (fun i => ⟨_,b.coords i⟩)
  intro g
  let e := ResidueField.mapEquiv (show W ≃+* W from b.st.action g)
  let t := IsAlgClosure.equivOfEquiv K K e
  have eq (a : W) : t (b.ψ a) = b.ψ (b.st.action g a) :=
    (IsAlgClosure.equivOfEquiv_algebraMap K K e (residue W a)).trans
      (congrArg b.q (ResidueField.map_residue ((show W ≃+* W from b.st.action g) : W →+* W) _))
  have r (a : k) : t (algebraMap k K a) = algebraMap k K a := by
    obtain ⟨a,rfl⟩ := b.e.surjective a
    obtain ⟨a,rfl⟩ := residue_surjective a
    rw [← b.coeff,eq,b.fix]
  let h : Gal(K/k) := AlgEquiv.ofRingEquiv (f := t) r
  obtain ⟨s,v⟩ := b.acts g
  have m : h ∈ group k x H := by
    refine ⟨s,fun i => ?_⟩
    change t (x i) = _
    rw [← b.variable_eq i,eq,b.acts_on g (v i)]
  exact ⟨⟨h,m⟩,b.unique fun a => (b.action _ a).trans (eq a)⟩

end SpecialFiber

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
