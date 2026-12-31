/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:36:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CoordinatePermutations
public import CatLib.FusionCategory.Frobenius.LiftedLayers
public import CatLib.FusionCategory.Frobenius.ColoredCover

/-! # Deck transformations of the colored Witt lift -/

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

open CatLib.Frobenius.External.Companion.Specialization.Witt WittVector
attribute [local instance] witt_zero

variable {p m : ℕ} [Fact p.Prime] [CharP k p] [CharP K p] [PerfectRing k p] [PerfectRing K p]
variable {H : Subgroup (Equiv.Perm (Fin n))} {h : AlgebraicIndependent k x} {hn : (n:k) ≠ 0}
    {L : IntermediateField k K} {y : Form n → Kˣ} {Y : Form n → (W p K)ˣ}
    {f : ∀ i, Flag k (values (units h hn)) i n}

variable {D T : Subring (W p K)} [Algebra (W p k) ℂ]

omit [CharP k p] [CharP K p] [PerfectRing k p] [PerfectRing K p] in
theorem labels (full : Full k x H) (z : Stable (lifted p k x H) T)
    (P : Realized m (embed p k K) (coords p x)
      (lift p (action (fieldOf k (units h hn)))) D T) :
    Labels P H z.action.range := by
  have eq (g : group k x H) (s : H) (hg : ∀ j, g.val (x j) = x (s.val j)) (i) :
      z.action g (P.var i) = P.var (s.val i) :=
    Subtype.ext (perm_coords g.val hg i)
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro _ ⟨_,g,rfl⟩ b
    exact Subtype.ext (Witt.fixed (φ := (autos k K).comp (group k x H).subtype)
      (fun a g => g.val.commutes a) b g)
  · rintro ⟨_,g,rfl⟩
    obtain ⟨s,hg⟩ := g.2
    exact ⟨s,eq g s hg⟩
  · intro s
    obtain ⟨g,hg⟩ := full s
    exact ⟨z.action.rangeRestrict g,eq g s hg⟩
  · rintro _ ⟨g,rfl⟩
    exact ⟨ordered h hn g H,RingEquiv.ext fun _ => Subtype.ext rfl⟩
  rintro ⟨_,g,rfl⟩ fix
  obtain ⟨u,rfl⟩ := restrict_ordered h hn g (fun j => by
    have e : move p g.val (coords p x j) = coords p x j := congrArg Subtype.val (fix j)
    have t := congrArg WittVector.constantCoeff e
    rw [move,Witt.residue,coords,show WittVector.constantCoeff (teichmuller p (x j)) = x j from
      teichmuller_coeff_zero p (x j)] at t
    exact t)
  exact ⟨u,RingEquiv.ext fun _ => Subtype.ext rfl⟩

variable [Algebra.IsAlgebraic (fieldOf k (units h hn)) K]
    [Algebra (fieldOf k (units h hn)) L] [IsScalarTower (fieldOf k (units h hn)) L K]
    [FiniteDimensional (fieldOf k (units h hn)) L] [IsGalois (fieldOf k (units h hn)) L]
    [IsAlgClosed K] [IsAlgClosed k]
    (A : Layer m (units h hn) y L f) (B : LiftData k m (units h hn) y (forms p h hn) Y)

def Invariant (x : Fin n → K) (H : Subgroup (Equiv.Perm (Fin n))) (L : IntermediateField k K) : Prop :=
  ∀ g : group k x H, ∀ z ∈ L, g.val z ∈ L

omit [Algebra (W p k) ℂ] in
theorem stable (st : Invariant x H L) : Stable (lifted p k x H) (A.total B) := by
  intro g z hz
  obtain ⟨s,t⟩ := g.2
  exact A.move_open B g.val (perm_forms h hn g.val t) (st g) hz

omit [Algebra (W p k) ℂ] in
theorem action_kernel (st : Invariant x H L) (U : A.Algebraized B) (g : group k x H) :
    (stable A B st).action g = 1 ↔ ∀ z ∈ L, g.val z = z := by
  have coord (i) : x i ∈ L := A.contains ((field_eq h hn).symm ▸
    (show x i ∈ IntermediateField.adjoin k (range x) from
      IntermediateField.subset_adjoin _ _ (mem_range_self _)))
  have test (u : Gal(K/(fieldOf k (units h hn)))) :
      (stable A B st).action (ordered h hn u H) = 1 ↔ ∀ z ∈ L, u z = z := by
    rw [show (stable A B st).action (ordered h hn u H) = U.cover.stable.action u from
      RingEquiv.ext fun _ => Subtype.ext rfl]
    exact U.kernel u
  constructor
  · intro e
    obtain ⟨u,rfl⟩ := restrict_ordered h hn g (fun j => by
      let d := (witt_parameters (p := p) h hn).var j
      have v : move p g.val (coords p x j) = coords p x j :=
        congrArg Subtype.val (RingEquiv.congr_fun e (Subring.inclusion U.cover.le d))
      have t := congrArg WittVector.constantCoeff v
      rw [move,Witt.residue,coords,show WittVector.constantCoeff (teichmuller p (x j)) = x j from
        teichmuller_coeff_zero p (x j)] at t
      exact t)
    exact (test u).mp e
  intro z
  obtain ⟨u,rfl⟩ := restrict_ordered h hn g (fun j => z _ (coord j))
  exact (test u).mpr z

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
