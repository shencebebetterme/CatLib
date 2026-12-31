/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 16:35:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RefinementImage
public import CatLib.FusionCategory.Frobenius.WittScales
public import CatLib.FusionCategory.Frobenius.PowerLifting

/-! # Reduction of covers of relative degree prime to the residue characteristic -/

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

variable [Algebra.IsAlgebraic (fieldOf k (units h hn)) K]
    [Algebra (fieldOf k (units h hn)) L] [IsScalarTower (fieldOf k (units h hn)) L K]
    [FiniteDimensional (fieldOf k (units h hn)) L] [IsGalois (fieldOf k (units h hn)) L]
    [IsAlgClosed K] [IsAlgClosed k]
    (A : Layer m (units h hn) y L f) (B : LiftData k m (units h hn) y (forms p h hn) Y)
variable [Algebra (W p k) ℂ] (U : A.Algebraized B)
    (P : Realized m (embed p k K) (coords p x)
      (lift p (action (fieldOf k (units h hn)))) (openBase (embed p k K) (weight (forms p h hn)))
      (A.total B))


open CatLib.PlaneConfiguration ColoredBraid Sphere Mixed IsLocalRing ColoredCoordinates
attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed

variable {ι : Type*} {w : Fin n → ι} {D : Type} [Group D] {t : stabilizer w →* D}
    {l : Type} [Field l] [Finite l] [CharP l p] (e : k ≃+* AlgebraicClosure l)
    (R₀ : RootFrame (colorExtension w l))
    [Algebra (FractionRing (W p k)) ℂ] [IsScalarTower (W p k) (FractionRing (W p k)) ℂ]
    [Algebra.IsAlgebraic (FractionRing (W p k)) ℂ]

include U e in
theorem realize_refinement (st : Invariant x (colorPerm w) L) (full : Full k x (colorPerm w))
    (pos : 0 < n) (large : n < p) (cop : ¬ p ∣ m)
    (kill : ∀ b ∈ twists (stabilizer w), t b ^ m = 1) :
    let lab := labels full (stable A B st) P
    ∀ M : Refinement p lab A.pos t, PointModel M.base →
      ∃ g : colorGroup R₀ m →* D, IsOpen (g.ker : Set (colorGroup R₀ m)) ∧ Surjective g := by
  intro lab M model
  obtain ⟨N,_,_,⟨F⟩⟩ := M.field_exists pos model
  obtain ⟨V,s,v⟩ := Shrinking.valuation p (WittVector.irreducible p (k := k)).not_isUnit
  have : CharP (ResidueField V) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr v
  have := wit_infinite s
  obtain ⟨a,_⟩ := wit_equiv s
  obtain ⟨W',g⟩ := gauss_exists V F.independent
  obtain ⟨u,T⟩ := tame_pieces A B U P st full pos large kill cop V s M F g
  obtain ⟨E,_,_,_,⟨Z⟩⟩ := Detectors.frame w l
  have : CharP E p := charP_of_injective_algebraMap (algebraMap (AlgebraicClosure l) E).injective p
  exact F.finite_image T (wit_cofinal s) (a.trans e) Z R₀ (Z.pure R₀ p)

/-- The analytic input for refinements is Riemann existence on the
smooth affine ordered configuration space with nonzero sum. -/
def CoverFunctions (n : ℕ) : Prop :=
  ∀ {Z G : Type} [TopologicalSpace Z] [Nonempty Z] [Group G] [Finite G]
    [MulAction G Z] {q : C(Z,Space n)}, IsQuotientCoveringMap q G → PointModel q

variable {Q : Type} [Group Q] {π : Diagonal.group k x (colorPerm w) →* Q}

include U P e in
theorem extends_record (st : Invariant x (colorPerm w) L) (full : Full k x (colorPerm w))
    (pos : 0 < n) (large : n < p) (cop : ¬ p ∣ m)
    (through : Through L π) (sur : Surjective π) (unram : Unramified h hn L π)
    (model : CoverFunctions n) :
    ∃ q : stabilizer w →* Q, Surjective q ∧ (∀ b ∈ twists (stabilizer w), q b ^ m = 1) ∧
      Images.Extends p (colorGroup R₀ m) (twists (stabilizer w)) m q := by
  let _ := scalarTower P.params P.layer.le
  let lab := labels full (stable A B st) P
  let _ := lab.scalar.action
  obtain ⟨V,zero,q,r⟩ := bounded_record A B U P st full through sur unram
  have a := good_origin (Fact.out : p.Prime) zero large
  obtain ⟨onto,bounds⟩ := r.image pos a
  refine ⟨_,onto,bounds,?_⟩
  intro D _ _ t surj kill relative
  obtain ⟨M⟩ := lab.refine A.pos pos a q t surj r relative
  exact realize_refinement A B U P e R₀ st full pos large cop kill M (model M.ordered_cover)

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
