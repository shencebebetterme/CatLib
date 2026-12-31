/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 20:52:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RegularTransport
public import CatLib.FusionCategory.Frobenius.SimpleSplitting

/-! # Splitting via a single good Frobenius on the image algebra. -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Pencil
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F G : Type} [Group F] [TopologicalSpace F] [Group G] [TopologicalSpace G]
    {x : F}


open External.Companion External.Companion.Weights Module Growth Growth.Regular
variable {A V : Type} [Ring A] [Algebra ℂ A] [AddCommGroup V] [Module ℂ V]
  {ℓ p : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}


variable [FiniteDimensional ℂ V] {ρ : Representation ℂ G V}

omit [TopologicalSpace G] in
theorem regular_implies_splitting (h : (lhs ρ).IsSemisimpleRepresentation) :
    ρ.IsSemisimpleRepresentation := by
  let b := Module.finBasis ℂ V
  let m (i) : imageAlgebra ρ →ₗ[ℂ] V :=
    (LinearMap.applyₗ (R := ℂ) (b i)).comp (imageAlgebra ρ).val.toLinearMap
  refine Disk.Slots.by_images (fun _ => imageAlgebra ρ) ρ (fun _ => lhs ρ)
    m (fun _ _ _ => rfl) ?_ (fun _ => h)
  intro v
  refine ⟨fun i => b.repr v i • 1,?_⟩
  simp_rw [map_smul]
  exact b.sum_repr v

/-- We choose the prime after fixing the representation and the chart.
It can still be chosen before the automorphism or any return exponent. -/
def Suitable (κ : ℂ ≃+* PadicAlgCl ℓ) (p : ℕ) (D : Chart x G)
    (ρ : Representation ℂ G V) : Prop := Avoids κ p (D.action (lhs ρ))

open Filter
theorem suitable [IsTopologicalGroup F] [T2Space F] [CompactSpace F]
    [TotallyDisconnectedSpace F] (D : Chart x G)
    (c : PlaceContinuous κ.toRingHom ρ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → Suitable κ p D ρ :=
  eventually_avoids (D.continuous (left_continuous c))

theorem Transport.splitting [IsTopologicalGroup F] [IsTopologicalGroup G] {D : Chart x G}
    {α : F →* F} {σ : G →* G} {u : End ℂ (imageAlgebra ρ)}
    (t : Transport ρ σ u) (c : PlaceContinuous κ.toRingHom ρ) (h : Periodic ρ)
    (a : Suitable κ p D ρ) (w : D.Compatible α σ) (s : Surjective α)
    (j : ∀ k : ℕ, 0 < k → Chart.Test κ p x (power α k)) :
    ρ.IsSemisimpleRepresentation :=
  regular_implies_splitting (t.regular c h a w s j)

end CatLib.Frobenius.Pencil
