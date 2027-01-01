/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:54:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.IntegralTurns

/-! # Markings in a finite monodromy image
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {n : ℕ} {k K R S : Type} [Field k] [Field K] [Algebra k K]
    [CommRing R] [CommRing S] {x : Fin n → K}

open PathGeometry Shrinking Travel
open scoped unitInterval

variable {V : ValuationSubring ℂ} {Z : Set (Form n)} {b : Space n} {γ : Path b b}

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

variable {g : Gal(K/(fieldOf k (units h hn)))}

open CatLib.PlaneConfiguration ColoredBraid Sphere
variable {ι : Type*} {w : Fin n → ι} {Q : Type} [Group Q]
    {π : group k x (colorPerm w) →* Q}

def Generator (π : group k x (colorPerm w) →* Q)
    (i : Choice (Form n)) (Z : Set (Form n)) (c : Form n → k) (d : Form n) (q : Q) : Prop :=
  ∃ g : Gal(K/(fieldOf k (units h hn))), Above L i Z c g ∧
    IsPrimitiveRoot (A.phase d g) m ∧ IsConj (π (ordered h hn g (colorPerm w))) q

/-- The two directions apply to the same quotient map.
The first specifies the marking of a given twist. The second finds a
twist above every direction met by the detecting curves. -/
structure Marks (π : group k x (colorPerm w) →* Q) (q : stabilizer w →* Q) : Prop where
  prescribed : ∀ {b : stabilizer w} {s : Equiv.Perm (Fin n)} {S : Set (Fin n)} {e : Edge n},
    IntegralTurn b s S e → ∀ i, Priority (vanishing S) i →
      Generator A π i (vanishing S) (terms S (numbered k s) 1) (diff e) (q b)
  directions : ∀ {Z : Set (Form n)} {c : Form n → k} {d : Form n}, Shape k Z c d →
    ∀ i, Priority Z i → ∃ b ∈ twists (stabilizer w), Generator A π i Z c d (q b)

variable {A B U P} {T : Reading (Colored (colorPerm w)) Q}

theorem Records.marks (r : Records A B U P π T)
    (W₀ : WittPlace p k) (pos : 0 < n) (large : n < p)
    (bounds : Bounds W₀.V (colorPerm w) m T) :
    Marks A π (braidImage pos T) := by
  constructor
  · intro b s S e t i o
    obtain ⟨a,u,d,l,h⟩ := t.read pos (T := T) large W₀.j
    obtain ⟨g,q,prim,z⟩ := r.generator o W₀ d l
    exact ⟨g,q,prim,z.trans h⟩
  intro Z c d e i o
  obtain ⟨a,u,h,l,b,m,z⟩ := e.turn pos W₀ bounds (good_origin Fact.out W₀.zero large)
  obtain ⟨g,q,prim,t⟩ := r.generator o W₀ h l
  exact ⟨b,m,g,q,prim,t.trans z⟩

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
