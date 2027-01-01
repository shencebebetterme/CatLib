/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:04:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.GlobalInertia
public import CatLib.FusionCategory.Frobenius.MarkedInertia.CompactMarkings

/-! # Detecting the inertia of a curve by a profinite marking
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open CatLib.PlaneConfiguration ColoredBraid Sphere
variable {n : ℕ} {k K : Type} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] {x : Fin n → K}
    {ι : Type*} {w : Fin n → ι} {Q R : Type} [Group Q] [Group R]
    {π : group k x (colorPerm w) →* Q} {q : stabilizer w →* Q}
    {h : AlgebraicIndependent k x} {hn : (n:k) ≠ 0} {m : ℕ}
    {L : IntermediateField k K} {y : Form n → Kˣ}
    {A : Layer m (units h hn) y L (flags h hn)}
    {i : Choice (Form n)} {Z : Set (Form n)} {c : Form n → k} {d : Form n}
    {g a : Gal(K/(fieldOf k (units h hn)))}
    [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    [TotallyDisconnectedSpace Q]

def MarkedLevels (h : AlgebraicIndependent k x) (hn : (n:k) ≠ 0)
    (π : group k x (colorPerm w) →* Q) (q : stabilizer w →* Q) : Prop :=
  ∀ N : OpenNormalSubgroup Q, RealizedAt h hn ((Images.project N).comp π) ((Images.project N).comp q)

variable [Algebra.IsAlgebraic (fieldOf k (units h hn)) K] [IsAlgClosed K]

theorem MarkedLevels.cyclic (r : MarkedLevels h hn π q) (z : Shape k Z c d) (pr : Priority Z i)
    (v : Above (⊤ : IntermediateField k K) i Z c g) :
    Covered (q '' twists (stabilizer w)) (π (ordered h hn g (colorPerm w))) :=
  covered_limit q fun N => (r N).cyclic z pr v

/-- All finite quotients are tested against the same compact subgroup.
The primitive element used to test a particular quotient may vary. -/
def PrimitiveAt (h : AlgebraicIndependent k x) (hn : (n:k) ≠ 0)
    (π : group k x (colorPerm w) →* Q) (i : Choice (Form n)) (Z : Set (Form n))
    (c : Form n → k) (d : Form n) (H : Subgroup Q) : Prop :=
  ∀ {m : ℕ} {L : IntermediateField k K} {y : Form n → Kˣ}
    (A : Layer m (units h hn) y L (flags h hn)), (m:K) ≠ 0 →
      ∃ g : Gal(K/(fieldOf k (units h hn))), Above (⊤ : IntermediateField k K) i Z c g ∧
        IsPrimitiveRoot (A.phase d g) m ∧ π (ordered h hn g (colorPerm w)) ∈ H

variable {b : stabilizer w} {s : Equiv.Perm (Fin n)} {S : Set (Fin n)} {e : Edge n}
    {H : Subgroup Q} {p : ℕ} [CharP k p]

theorem MarkedLevels.prescribed (r : MarkedLevels h hn π q) (large : n < p)
    (t : IntegralTurn b s S e) (o : Priority (vanishing S) i)
    (prim : PrimitiveAt h hn π i (vanishing S) (terms S (numbered k s) 1) (diff e) H)
    (cl : IsCompact (H : Set Q)) : ∃ y ∈ H, IsConj y (q b) := by
  apply compact_conj cl
  intro N
  obtain ⟨m,L,_,_,_,_,y,A,ne,d,r⟩ := r N
  obtain ⟨u,v,_,con⟩ := r.prescribed t i o
  obtain ⟨g,a,pr,hg⟩ := prim A ne
  have z := Shape.cluster (numbered_cluster (k := k) large s S) t.1
  obtain ⟨x,e,eq⟩ := A.image_generated (d.ordered_map (h := h) (hn := hn))
    (z.crosses h hn) (lower_point a) v pr
  refine ⟨_,H.pow_mem hg e,?_⟩
  rw [map_pow]
  exact (isConj_iff.mpr ⟨x,eq.symm⟩).trans con

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
