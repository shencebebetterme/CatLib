/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 15:30:36 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RootTests
public import CatLib.FusionCategory.Frobenius.LayerRatios
public import CatLib.FusionCategory.Frobenius.OpenRefinement

/-! # Valuation charts of a joint configuration cover -/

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

section
open Mixed IsLocalRing
variable {N G : Type} [Field N] [Algebra ℂ N] [Group G]
    {V : ValuationSubring ℂ} {W : ValuationSubring N} {z y : Fin n → N}
    {ρ : G →* RingAut N} {m : ℕ} {a : Form n → Nˣ}
    {i : Choice (Form n)}

/-- Root charts for a single extension of the generic valuation.
The tests on each piece concern the group fixing its root coordinates. -/
structure Tame (V : ValuationSubring ℂ) (W : ValuationSubring N)
    (ρ : G →* RingAut N) (z : Fin n → N) (a : Form n → Nˣ) (m : ℕ) : Prop where
  pos : 0 < m
  nz : (n : ResidueField V) ≠ 0
  val : ∀ b, (a b).val = form z b
  gal : Over ρ (fixedField ℂ z)
  ind : AlgebraicIndependent ℂ z
  gauss : Gauss V W z
  vertical : Distinct ρ W
  pieces : ∀ i, ∃ (y : Fin n → N) (b : MvPolynomial (Fin n) V),
    (∀ j, y j ^ m ∈ baseRing (scalar V N) (weight a) i) ∧
    Mixed.Tests V y (ρ.comp (keeps ρ y).subtype) (piece V a i y) b W

end

open CatLib.Frobenius.External.Companion.Specialization.Witt WittVector
attribute [local instance] witt_zero

variable {p m : ℕ} [Fact p.Prime] [CharP k p] [CharP K p] [PerfectRing k p] [PerfectRing K p]
variable {H : Subgroup (Equiv.Perm (Fin n))} {h : AlgebraicIndependent k x} {hn : (n:k) ≠ 0}
    {L : IntermediateField k K} {y : Form n → Kˣ} {Y : Form n → (W p K)ˣ}
    {f : ∀ i, Flag k (values (units h hn)) i n}

variable [Algebra.IsAlgebraic (fieldOf k (units h hn)) K]
    [Algebra (fieldOf k (units h hn)) L] [IsScalarTower (fieldOf k (units h hn)) L K]
    [FiniteDimensional (fieldOf k (units h hn)) L] [IsGalois (fieldOf k (units h hn)) L]
    [IsAlgClosed K] [IsAlgClosed k]
    (A : Layer m (units h hn) y L f) (B : LiftData k m (units h hn) y (forms p h hn) Y)
variable [Algebra (W p k) ℂ] (U : A.Algebraized B)
    (P : Realized m (embed p k K) (coords p x)
      (lift p (action (fieldOf k (units h hn)))) (openBase (embed p k K) (weight (forms p h hn)))
      (A.total B))


open CatLib.PlaneConfiguration ColoredBraid Sphere Mixed IsLocalRing
variable {ι : Type*} {w : Fin n → ι} {D : Type} [Group D] {t : stabilizer w →* D}

include U P in
theorem tame_pieces (st : Invariant x (colorPerm w) L) (full : Full k x (colorPerm w))
    (pos : 0 < n) (large : n < p) (kill : ∀ b ∈ twists (stabilizer w), t b ^ m = 1)
    (cop : ¬ p ∣ m) (V : ValuationSubring ℂ) [CharP (ResidueField V) p]
    [Infinite (ResidueField V)] (s : ∀ b : W p k, algebraMap (W p k) ℂ b ∈ V) :
    let lab := labels full (stable A B st) P
    ∀ M : Refinement p lab A.pos t, ∀ {N : Type} [Field N] [Algebra ℂ N] (F : M.FieldData N),
    ∀ {R : ValuationSubring N}, Gauss V R F.z → ∃ a, Tame V R F.orderedAction F.z a m := by
  intro _ M N _ _ F R g
  have nz : (n : ResidueField V) ≠ 0 := fun e => (Nat.not_dvd_of_pos_of_lt pos large)
    ((CharP.cast_eq_zero_iff _ p _).mp e)
  let a := units F.independent (nonzero_nat hn)
  have v := F.vertical s g cop
  refine ⟨a,A.pos,nz,fun _ => rfl,F.galois,F.independent,g,v,fun i => ?_⟩
  obtain ⟨r,eq,t⟩ := lifted_axes A B U P st full pos large kill i M F
  obtain ⟨b,u⟩ := root_tests (f i) (a := a) (fun _ => rfl) eq nz A.pos F.independent
    F.galois g v t (fun _ => F.open_distinct)
  refine ⟨r,b,fun j => ?_,u⟩
  change (r ^ m) j ∈ _
  rw [eq,← ratio_coord (f i) (a := a) (fun _ => rfl)]
  exact (f i).coords (chart _ _ _) j

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
