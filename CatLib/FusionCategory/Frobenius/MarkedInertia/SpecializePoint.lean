/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:37:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.ResidueLimits
public import CatLib.FusionCategory.Frobenius.MarkedInertia.PointConjugacy

/-! # Keeping the residue map in the reduction of point inertia
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open IntermediateField CatLib.Frobenius.External.Companion.Specialization.Witt WittVector
attribute [local instance] witt_zero

variable {k K E : Type} [Field k] [Field K] [Algebra k K] [Fintype E] {n m p : ℕ}
    [Fact p.Prime] [CharP k p] [CharP K p] [PerfectRing k p] [PerfectRing K p]
    {a y : E → Kˣ} {L : IntermediateField k K}
    {f : ∀ i, Flag k (values a) i n} {c Y : E → (W p K)ˣ}

namespace Layer

variable [Algebra.IsAlgebraic (fieldOf k a) K]
    [Algebra (fieldOf k a) L] [IsScalarTower (fieldOf k a) L K]
    [FiniteDimensional (fieldOf k a) L] [IsGalois (fieldOf k a) L]
    [IsAlgClosed K] (A : Layer m a y L f) (B : LiftData k m a y c Y)
variable [IsAlgClosed k]

open Shrinking
open scoped unitInterval

variable {A B} (U : A.Algebraized B) {α : Type}
    {u : Ultrafilter α} {V : ValuationSubring ℂ} {i : Choice E}
    {ℓ : α → I → A.total B →+* ℂ} {g : Gal(K/(fieldOf k a))}


theorem Algebraized.limit_point (p0 : (p : IsLocalRing.ResidueField V) = 0)
    (cont : ∀ l b, Continuous (fun t => ℓ l t b))
    (base : baseRing (embed p k K) (weight c) i ≤ limits u ℓ V)
    (ends : ∀ l b, ℓ l 1 (U.cover.stable.action g b) = ℓ l 0 b) :
    ∃ ψ : charts (weight a) L i →+* IsLocalRing.ResidueField V,
      FixesPoint ψ g ∧ ∀ b : A.total B, b.val ∈ baseRing (embed p k K) (weight c) i →
      ∀ r, Residual u V (fun j t => ℓ j t b) r →
      ∀ z : charts (weight a) L i, z.val = constantCoeff b.val → ψ z = r := by
  let M := A.symmetries B
  let T := A.lift_frames B
  obtain ⟨θ,t,r⟩ := restriction_residual ((A.lift_base B).le_local i)
    (T.atlas.local_le i) (U.int i) cont base
    (aut := (M.local_stable i).action g)
    (fun l x => ends l (Subring.inclusion (T.atlas.local_le i) x))
  obtain ⟨ψ,e⟩ := residue_factor (U.onto i) T.red (fun _ => T.atlas.local_drop i) θ p0
  refine ⟨ψ,(FixesPoint.iff_act (M.stable i)).mpr ?_,?_⟩
  · intro x
    obtain ⟨a,rfl⟩ := residue_surj (U.onto i) x
    rw [← M.compatible i (U.onto i) g a,e,e,t a]
  intro b m y v z h
  let x : T.atlas.localRing i := ⟨b.val,(A.lift_base B).le_local i m⟩
  rw [show z = residueMap constantCoeff (U.onto i) x from Subtype.ext h,e]
  exact r x y v

end Layer

end CatLib.Frobenius.External.Companion.Specialization.Arrangement
