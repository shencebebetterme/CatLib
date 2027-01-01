/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:45:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.SpecifiedLimits
public import CatLib.FusionCategory.Frobenius.MarkedInertia.LiftedPowers
public import CatLib.FusionCategory.Frobenius.MarkedInertia.EndpointWinding

/-! # A turn gives a generator of inertia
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


/-- The specified form makes one positive turn along the loop. -/
def Once (γ : Path b b) (d : Form n) : Prop :=
  ∃ u : ℂ, u ≠ 0 ∧ ∀ t, form (γ t).val d = u * (round t : ℂ)

theorem primitive_endpoint (d : Form n) (turn : Once γ d)
    (ends : Endpoint P γ (U.cover.stable.action g)) :
    IsPrimitiveRoot (A.phase d g) m := by
  obtain ⟨u,ne,e⟩ := turn
  refine ⟨A.phase_pow _ _,fun r eq => ?_⟩
  let z : A.total B := ⟨_,A.total_root B d none⟩
  have root : z.val ^ m = form (coords p x) d := by
    change (Y d / Y none).val ^ m = _
    rw [ratio_power B.root,show forms p h hn none = 1 from Units.ext rfl,div_one]
    rfl
  exact ends.divides A.pos root ne e (A.action_power B U _ _ eq (Units.ext rfl))

theorem specializes_generator {i : Choice (Form n)} (prio : Priority Z i)
    (w : WittPlace p k) {c : Form n → k} (d : ShrinksTo w.V w.j Z c γ)
    {a : Form n} (turn : Once γ a)
    (ends : ∀ {y : Space n} {e : Path y y} {r : Path b y}, Fills r e γ r →
      Endpoint P e (U.cover.stable.action g)) :
    Above L i Z c g ∧ IsPrimitiveRoot (A.phase a g) m :=
  ⟨specializes_to A B U P prio w d ends,primitive_endpoint A B U P a turn (ends (self_fill γ))⟩

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
