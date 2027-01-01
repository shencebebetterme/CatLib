/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:46:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.RecordedConjugacy

/-! # Marked inertia of every turn in one finite quotient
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


variable {Q : Type} [Group Q] {π : group k x H →* Q}

def Records     (π : group k x H →* Q) (T : Reading (Colored H) Q) : Prop :=
  ∀ {a : Space n} (γ : Path a a), ∃ g : Gal(K/(fieldOf k (units h hn))),
    (∀ {y : Space n} {e : Path y y} {r : Path a y}, Fills r e γ r →
      Endpoint P e (U.cover.stable.action g)) ∧
    IsConj (π (ordered h hn g H)) (walk T (γ.map (forget H).continuous))

include U P in
theorem read_quotient
    (st : Invariant x H L) (full : Full k x H)
    (through : Through L π) (sur : Surjective π) :
    let _ := scalarTower P.params P.layer.le
    let lab := labels full (stable A B st) P
    let _ := lab.scalar.action
    ∃ q : (stable A B st).action.range →* Q,
      let T := record (lab.regular (marking H) A.pos) q
      (∀ b, Surjective (read T b)) ∧ Records A B U P π T := by
  obtain ⟨q,s,e⟩ := project_group A B U st through sur
  let lab := labels full (stable A B st) P
  let _ := scalarTower P.params P.layer.le
  let _ := lab.scalar.action
  obtain ⟨onto,along⟩ := lab.records_conjugacy (marking H) A.pos q s
  refine ⟨q,onto,fun {a} γ => ?_⟩
  obtain ⟨⟨_,g,rfl⟩,ends,conj⟩ := along γ
  exact ⟨g,ends,by rw [← e]; exact conj⟩


variable {A B U P} {T : Reading (Colored H) Q}

theorem Records.bounds (r : Records A B U P π T)
    (onto : ∀ a, Surjective (read T a)) (through : Through L π)
    (unram : Unramified h hn L π) (w : WittPlace p k) :
    Bounds w.V H m T := by
  refine ⟨onto,?_,?_⟩
  · intro b γ Z d
    obtain ⟨g,ends,q⟩ := r γ
    obtain ⟨i,prio⟩ := priority Z
    have t := specializes A B U P prio w.bounded w.zero d ends
    obtain ⟨a,e⟩ := isConj_iff.mp q
    rw [← e,conj_pow,← map_pow,ordered_power,through _ (A.power t),mul_one,mul_inv_cancel]
  intro b γ d
  obtain ⟨g,ends,q⟩ := r γ
  obtain ⟨a,e⟩ := isConj_iff.mp q
  have t := specializes A B U P (translation_priority n) w.bounded w.zero d ends
  rw [← e,unram _ (interior h hn) _ t,mul_one,mul_inv_cancel]

theorem Records.generator (r : Records A B U P π T)
    {i : Choice (Form n)} (prio : Priority Z i)
    (w : WittPlace p k) {c : Form n → k} (d : ShrinksTo w.V w.j Z c γ)
    {a : Form n} (turn : Once γ a) :
    ∃ g : Gal(K/(fieldOf k (units h hn))), Above L i Z c g ∧
      IsPrimitiveRoot (A.phase a g) m ∧
      IsConj (π (ordered h hn g H)) (walk T (γ.map (forget H).continuous)) := by
  obtain ⟨g,e,q⟩ := r γ
  obtain ⟨t,l⟩ := specializes_generator A B U P prio w d turn e
  exact ⟨g,t,l,q⟩

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
