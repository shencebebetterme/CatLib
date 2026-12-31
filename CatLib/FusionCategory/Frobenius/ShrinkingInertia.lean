/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:50:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitReading
public import CatLib.FusionCategory.Frobenius.CollisionCharts
public import CatLib.FusionCategory.Frobenius.DiagonalQuotient
public import CatLib.FusionCategory.Frobenius.LimitInertia
public import CatLib.FusionCategory.Frobenius.TranslationChart

/-! # Specializing a full family of lifts -/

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

open PathGeometry Shrinking Travel
open scoped unitInterval

variable {V : ValuationSubring ℂ} {Z : Set (Form n)} {b : Space n} {γ : Path b b}

def Shrinks (V : ValuationSubring ℂ) (Z : Set (Form n)) {b : Space n} (γ : Path b b) : Prop :=
  ∃ (α : Type) (u : Ultrafilter α) (a : α → Space n)
    (d : ∀ j, Path (a j) (a j)), Direction u V (fun j t => d j t) Z ∧
      ∀ j, ∃ r : Path b (a j), Fills r (d j) γ r

open CatLib.Frobenius.External.Companion.Specialization.Witt WittVector
attribute [local instance] witt_zero

variable {p m : ℕ} [Fact p.Prime] [CharP k p] [CharP K p] [PerfectRing k p] [PerfectRing K p]
variable {H : Subgroup (Equiv.Perm (Fin n))} {h : AlgebraicIndependent k x} {hn : (n:k) ≠ 0}
    {L : IntermediateField k K} {y : Form n → Kˣ} {Y : Form n → (W p K)ˣ}
    {f : ∀ i, Flag k (values (units h hn)) i n}

variable {Q : Type} [Group Q] {π : group k x H →* Q}

/-- On the original quotient, point inertia is killed wherever all
coordinates are finite and the differences are invertible. -/
def Unramified (h : AlgebraicIndependent k x) (hn : (n:k) ≠ 0)
    (L : IntermediateField k K) (π : group k x H →* Q) : Prop :=
  ∀ D : Subring K, Interior k x D → ∀ g : Gal(K/(fieldOf k (units h hn))),
    AtPoint L D g → π (ordered h hn g H) = 1

theorem ordered_power (g : Gal(K/(fieldOf k (units h hn)))) (m : ℕ) :
    (ordered h hn g H)^m = ordered h hn (g^m) H := by
  induction m with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ m ih => rw [pow_succ,pow_succ,ih]; rfl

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

theorem specializes {i : Choice (Form n)} (prio : Priority Z i)
    (sc : ∀ a, algebraMap (W p k) ℂ a ∈ V) (zero : (p : IsLocalRing.ResidueField V) = 0)
    (d : Shrinks V Z γ)
    (ends : ∀ {y : Space n} {e : Path y y} {r : Path b y}, Fills r e γ r →
      Endpoint P e (U.cover.stable.action g)) :
    AtPoint L (ring k (weight (units h hn)) i) g := by
  obtain ⟨α,u,a,d,hz,path⟩ := d
  let _ := scalarTower P.params P.layer.le
  have t (j : α) : ∃ l : C(I,Point (W p k) (A.total B)),
      P.project ∘ l = d j ∧ ∀ v, (l 1).hom (U.cover.stable.action g v) = (l 0).hom v :=
    ends (path j).choose_spec
  choose l proj act using t
  exact U.limit_inertia zero (fun j a => (Point.continuous a).comp (l j).continuous)
    (base_limits (val_forms p h hn) P sc hz prio (fun j => l j) (fun j => congrFun (proj j))) act

/-- Only the translation loop has to vanish before taking powers. -/
structure Bounds (V : ValuationSubring ℂ) (H : Subgroup (Equiv.Perm (Fin n))) (m : ℕ)
    (T : Reading (Colored H) Q) : Prop where
  onto : ∀ b, Surjective (read T b)
  twist : ∀ {b : Space n} (γ : Path b b) {Z}, Shrinks V Z γ →
    walk T (γ.map (forget H).continuous) ^ m = 1
  translation : ∀ {b : Space n} (γ : Path b b), Shrinks V (onlySum n) γ →
    walk T (γ.map (forget H).continuous) = 1

include U P in
theorem bounded_record (st : Invariant x H L)
    (full : Full k x H) (through : Through L π) (sur : Surjective π)
    (unram : Unramified h hn L π) :
    let _ := scalarTower P.params P.layer.le
    let lab := labels full (stable A B st) P
    let _ := lab.scalar.action
    ∃ V : ValuationSubring ℂ, (p : IsLocalRing.ResidueField V) = 0 ∧
      ∃ q : (stable A B st).action.range →* Q,
        Bounds V H m (record (lab.regular (marking H) A.pos) q) := by
  obtain ⟨V,sc,zero⟩ := Shrinking.valuation p (WittVector.irreducible p (k := k)).not_isUnit
  obtain ⟨q,s,e⟩ := project_group A B U st through sur
  let lab := labels full (stable A B st) P
  let _ := scalarTower P.params P.layer.le
  let _ := lab.scalar.action
  obtain ⟨onto,along⟩ := lab.recorded (marking H) A.pos q s
  refine ⟨V,zero,q,onto,?_,?_⟩
  · intro b γ Z d
    obtain ⟨⟨_,g,rfl⟩,ends,pow⟩ := along γ
    obtain ⟨i,prio⟩ := priority Z
    have atPoint := specializes A B U P prio sc zero d (g := g) ends
    apply pow
    let a := ordered h hn g H
    change q ((stable A B st).action.rangeRestrict a) ^ m = 1
    rw [e,← map_pow]
    apply through
    rw [show a ^ m = ordered h hn (g^m) H from ordered_power g m]
    exact A.power atPoint
  intro b γ d
  obtain ⟨⟨_,g,rfl⟩,ends,pow⟩ := along γ
  have atPoint := specializes A B U P (translation_priority n) sc zero d (g := g) ends
  rw [← pow_one (walk _ _)]
  apply pow
  change q ((stable A B st).action.rangeRestrict (ordered h hn g H)) ^ 1 = 1
  rw [e,pow_one]
  exact unram _ (interior h hn) _ atPoint

include U P in
theorem bounded_reading (st : Invariant x H L)
    (full : Full k x H) (through : Through L π) (sur : Surjective π)
    (unram : Unramified h hn L π) :
    ∃ V : ValuationSubring ℂ, (p : IsLocalRing.ResidueField V) = 0 ∧
      ∃ T : Reading (Colored H) Q, Bounds V H m T := by
  obtain ⟨V,zero,q,hq⟩ := bounded_record A B U P st full through sur unram
  exact ⟨V,zero,_,hq⟩

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
