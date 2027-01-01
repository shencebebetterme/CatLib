/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:54:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.MarkedImages
public import CatLib.FusionCategory.Frobenius.WittRefinement

/-! # The same finite image solves lifting problems and realizes the markings
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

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

open CatLib.PlaneConfiguration ColoredBraid Sphere Mixed IsLocalRing ColoredCoordinates
attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed

variable {ι : Type*} {w : Fin n → ι} {D : Type} [Group D] {t : stabilizer w →* D}
    {l : Type} [Field l] [Finite l] [CharP l p] (e : k ≃+* AlgebraicClosure l)
    (R₀ : RootFrame (colorExtension w l))
    [Algebra (FractionRing (W p k)) ℂ] [IsScalarTower (W p k) (FractionRing (W p k)) ℂ]
    [Algebra.IsAlgebraic (FractionRing (W p k)) ℂ]

variable {Q : Type} [Group Q] {π : Diagonal.group k x (colorPerm w) →* Q}

include U P e in
theorem marked_record (st : Invariant x (colorPerm w) L) (full : Full k x (colorPerm w))
    (pos : 0 < n) (large : n < p) (cop : ¬ p ∣ m)
    (through : Through L π) (sur : Surjective π) (unram : Unramified h hn L π)
    (model : CoverFunctions n) :
    ∃ q : stabilizer w →* Q, Marks A π q ∧ Surjective q ∧ (∀ b ∈ twists (stabilizer w), q b ^ m = 1) ∧
      Images.Extends p (colorGroup R₀ m) (twists (stabilizer w)) m q := by
  let _ := scalarTower P.params P.layer.le
  let lab := labels full (stable A B st) P
  let _ := lab.scalar.action
  obtain ⟨W₀⟩ := witt_place p k
  obtain ⟨q,onto,records⟩ := read_quotient A B U P st full through sur
  have r := records.bounds onto through unram W₀
  have a := good_origin (Fact.out : p.Prime) W₀.zero large
  obtain ⟨onto,bounds⟩ := r.image pos a
  refine ⟨_,records.marks W₀ pos large r,onto,bounds,?_⟩
  intro D _ _ t surj kill relative
  obtain ⟨M⟩ := lab.refine A.pos pos a q t surj r relative
  exact realize_refinement A B U P e R₀ st full pos large cop kill M (model M.ordered_cover)


end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
