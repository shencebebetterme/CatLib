/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 16:35:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.InteriorReduction
public import CatLib.FusionCategory.Frobenius.ConfigurationFactor
public import CatLib.FusionCategory.Frobenius.ReducedAction

/-! # Realization of the finite image of a refined braid covering -/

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

open CatLib.PlaneConfiguration PathGeometry Travel Topology
open ColoredBraid Sphere
variable {m : ℕ} {B G : Type} [CommRing B] [Group G]
    {e : B →+* R} {v : Fin n → R} {ρ : G →* RingAut R} {O S' : Subring R} [Algebra B ℂ]
    {H : Subgroup (Equiv.Perm (Fin n))} {J : Subgroup (RingAut S')}
    {P : Realized m e v ρ O S'} (A : Labels P H J)
variable {ι : Type*} {D : Type} [Group D] {w : Fin n → ι} [IsDomain R]
    {p : ℕ} {lab : Labels P (colorPerm w) J} {pos : 0 < m}
    {f : stabilizer w →* D}

namespace Refinement

variable (M : Refinement p lab pos f)

open Mixed IsLocalRing Detectors
open CatLib.Frobenius.External.Companion.Affine Affine.NormalExtension ColoredCoordinates

variable {M} {l : Type} [Field l] [Finite l] [Algebra (AlgebraicClosure l) K]
    [IsAlgClosed K] [Fact p.Prime] [CharP l p] [CharP K p]
    {N : Type} [Field N] [Algebra ℂ N]
    {X : NormalExtension (Base w l)} {C : Constants X l}
    {V : ValuationSubring ℂ} {W : ValuationSubring N} [Infinite (ResidueField V)]
    {a : Form n → Nˣ}

/-- The auxiliary sum divisor is removed before imposing the order
relations on every curve through the open configuration space. -/
theorem FieldData.finite_image (F : M.FieldData N)
    (T : Tame V W F.orderedAction F.z a m)
    (cof : Cofinal V) (e : ResidueField V ≃+* AlgebraicClosure l)
    (L : Frame C K) (Y : RootFrame X) (pure : PureExtension L.j p) :
    let B := (OpenChart.full C (divisor w l)).quotient Y.perm.ker m
    ∃ g : B →* D, IsOpen (g.ker : Set B) ∧ Surjective g := by
  obtain ⟨b⟩ := F.reduce T cof e (L.independent Y)
  let _ := scalarTower P.params P.layer.le
  let _ := lab.scalar.action
  have h := Frame.reduced_bounded pure b M.d T (FieldData.interior T) M.joint.image
  obtain ⟨g,o,s,_⟩ := h.factor
  exact ⟨g,o,s⟩

end Refinement

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
