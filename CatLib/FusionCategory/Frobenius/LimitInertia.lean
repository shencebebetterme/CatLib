/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:43:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PointPowers
public import CatLib.FusionCategory.Frobenius.ShrinkingReduction

/-! # Point inertia from a family of shrinking loops -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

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

/-- If all the base functions have bounded limiting values on a
standard chart, the common endpoint transformation reduces to point
inertia there. No extension of the paths across the center is required. -/
theorem Algebraized.limit_inertia (p0 : (p : IsLocalRing.ResidueField V) = 0)
    (cont : ∀ l b, Continuous (fun t => ℓ l t b))
    (base : baseRing (embed p k K) (weight c) i ≤ limits u ℓ V)
    (ends : ∀ l b, ℓ l 1 (U.cover.stable.action g b) = ℓ l 0 b) :
    AtPoint L (ring k (weight a) i) g := by
  let M := A.symmetries B
  obtain ⟨θ,t⟩ := restriction ((A.lift_base B).le_local i)
    ((A.lift_frames B).atlas.local_le i) (U.int i) cont base
    (aut := (M.local_stable i).action g)
    (fun l x => ends l (Subring.inclusion ((A.lift_frames B).atlas.local_le i) x))
  obtain ⟨ψ,h⟩ := M.specialize i (U.onto i) θ p0 (g := g) t
  refine ⟨_,inferInstance,ψ,fun b d e => ?_⟩
  rw [show d = (M.stable i).action g b from Subtype.ext e.symm]
  exact (h b).symm

end Layer

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
