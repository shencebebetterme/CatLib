/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:39:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.WittResidues

/-! # Specializing a shrinking loop with its collision parameters
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000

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


theorem specializes_to {i : Choice (Form n)} (prio : Priority Z i)
    (w : WittPlace p k) {c : Form n → k} (d : ShrinksTo w.V w.j Z c γ)
    (ends : ∀ {y : Space n} {e : Path y y} {r : Path b y}, Fills r e γ r →
      Endpoint P e (U.cover.stable.action g)) :
    Above L i Z c g := by
  obtain ⟨α,u,a,d,hz,path⟩ := d
  let _ := scalarTower P.params P.layer.le
  have t (j : α) : ∃ l : C(I,Point (W p k) (A.total B)),
      P.project ∘ l = d j ∧ ∀ v, (l 1).hom (U.cover.stable.action g v) = (l 0).hom v :=
    ends (path j).choose_spec
  choose l proj act using t
  obtain ⟨ψ,v,q⟩ := U.limit_point (i := i) (g := g) w.zero
    (fun j a => (Point.continuous a).comp (l j).continuous)
    (Specified.base_limits (val_forms p h hn) P w.bounded hz prio
      (fun j => l j) (fun j => congrFun (proj j))) act
  have z : Center (units h hn) L i Z c w.j ψ := by
    refine ⟨hz.nonzero,?_,?_⟩
    · intro d z e
      obtain ⟨r,rfl⟩ := constantCoeff_surjective p d
      apply q (algebraMap (W p k) (A.total B) r) (base_scalar _ _ _ r) _ _ z e
      exact (w.scalar u r).congr fun j t => ((l j t).hom.commutes r).symm
    intro s b m z e
    obtain ⟨x,e₁,v⟩ := Specified.ratio_point (val_forms p h hn) P hz (prio s b m)
      (fun j => l j) (fun j => congrFun (proj j))
    apply q x _ _ v z
    · rw [e₁,B.value,e]
    rw [e₁]
    exact chart _ _ i s b m
  exact z.above (A.base i) v

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
