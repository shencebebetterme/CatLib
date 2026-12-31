/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:19:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.ArithmeticExtension
public import CatLib.FusionCategory.Frobenius.ArithmeticMarkedLine

/-! # The finite-image input on the three-punctured line
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open IsLocalRing External.Companion Filter Topology
open External.Companion.Specialization External.Companion.Specialization.Mixed
open External.Companion.Specialization.Mixed.Line
variable {p ℓ : ℕ} {k : Type} [Field k] [Finite k]

def Unramified (k : Type) [Field k] {D R : Type} [Fintype D] [DecidableEq D] [CommRing R]
    (L : MRep (Rational.absolute k) D R) : Prop :=
  ∀ g ∈ Line.outside (Rational.const k) (Rational.coord k), L (Rational.includeGeo k g) = 1

def GeometricFinite (k : Type) [Field k] {D R : Type} [Fintype D] [DecidableEq D] [CommRing R]
    (L : MRep (Rational.absolute k) D R) : Prop :=
  (range (L.comp (Rational.includeGeo k))).Finite

/-- Geometric finiteness for continuous arithmetic representations
unramified away from zero, one and infinity. -/
def LineFiniteness (ℓ p : ℕ) : Prop :=
  ∀ (k : Type) [Field k] [Finite k] [CharP k p],
    ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
      [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharP R ℓ], Curve R →
    ∀ (D : Type) [Fintype D] [DecidableEq D] (L : MRep (Rational.absolute k) D R),
      Adic L → Unramified k L → GeometricFinite k L

variable {A N : Type} [Field A] [Field N] [Algebra A N] {x : N}
    {P : ProfiniteGrp.{0}} {π : Γ A x →* P} {F : P →* P} {f : P}

theorem LineFiniteness.fixed [CharP k p] (fin : LineFiniteness ℓ p)
    (r : Realization π (Rational.const k) (Rational.coord k) (Nat.card k) F f) :
    FixedFinite ℓ p F := by
  intro R _ _ _ _ _ _ _ c D _ _ L t _ U u
  obtain ⟨d⟩ := Rational.degree k
  obtain ⟨a,e,w⟩ := Rational.lifted r.coord r.base
  have : CompactSpace (Rational.absolute k) := geometric_compact
  have := Rational.disconnected k
  let j : Rational.geometric k →ₜ* P := ⟨r.η,r.continuous⟩
  obtain ⟨B,h,_,g⟩ := extend_geometric (Rational.closed_embedding k) d.kernel d.continuous
    (d.lift a w) (t.comp j) u.unit (by
      intro y z yz
      have v : z.toRingEquiv = r.β * y.toRingEquiv * r.β⁻¹ := by
        rw [← e]
        exact RingEquiv.ext fun b => DFunLike.congr_fun yz b
      exact (u.commutes _).trans
        (congrArg (fun x => L x * U) (r.acts y z v).symm))
  have m : Unramified k B := by
    intro y hy
    rw [g]
    exact (congrArg L (r.outside y hy)).trans (map_one _)
  apply (fin k R c D B h m).subset
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,rfl⟩ := r.onto x
  exact ⟨y,g y⟩

end CatLib.Frobenius.Deformation
