/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:35:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiveBasis
public import CatLib.FusionCategory.Frobenius.FiveConjugate

/-! # A finite family of cuts, colorings, and test vectors -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open ArtinBraid ColoredBraid groupCohomology Boundary Sphere
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {I : Type} [Fintype I] {J : Type*} [Fintype J] (τ : I ≃ J)
    {n r : ℕ} {w : Fin n → J} {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (Colored r w) V)
    (N : Normalizations τ σ) (b : cocycles₁ (Rep.of σ.dual))

local notation "A" => Rep.of σ.dual
local notation "G" => Colored r w


abbrev ColorOrders (w : Fin n → J) :=
  ↥(Set.range (fun a : GroupOn n => w ∘ endpointPerm n a))

def representative (v : ColorOrders w) : GroupOn n := v.property.choose

omit [Fintype J] in
theorem representative_spec (v : ColorOrders w) :
    w ∘ endpointPerm n (representative v) = v.val := v.property.choose_spec

variable [FiniteDimensional ℂ V]

/-- Fix a single braid per ordering of the colors and a single lifted
basis of the quotient by the common differences at each pentagon. -/
def CutTests : Prop :=
  ∀ (v : ColorOrders w) (i j k l : Fin n),
    0 < i.val → i < j → j < k → k < l →
    let U := Cuts.loop r w (representative v)
    BasisTest τ σ N b (U i k) (U j n) (U i l) (U k n) (U j l)

theorem cutTests_iff (hr : 0 < r) :
    CutTests τ σ N b ↔ FiveCuts τ σ N b := by
  constructor
  · intro H a i j k l hi hj hk hl hn
    let v : ColorOrders w := ⟨_,a,rfl⟩
    let p := Cuts.loop_period r w (representative v)
    have h := (basisTest_iff τ σ N b _ _ _ _ _ hr (p i k) (p j n) (p i l) (p k n) (p j l)).mp
      (H v ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨k,by omega⟩ ⟨l,hn⟩ hi hj hk hl)
    obtain ⟨g,hg⟩ := Cuts.conjugate_loops r w (representative v) a (representative_spec v)
    exact checkSpace_conjugate h (hg i k) (hg j n) (hg i l) (hg k n) (hg j l)
  · intro H v i j k l hi hj hk hl
    let p := Cuts.loop_period r w (representative v)
    exact (basisTest_iff τ σ N b _ _ _ _ _ hr (p i k) (p j n) (p i l) (p k n) (p j l)).mpr
      (H _ i j k l hi hj hk hl l.isLt)

theorem fivePeriods_iff_tests (hr : 0 < r) : FivePeriods τ σ ↔
    ∀ c : cocycles₁ A, ∃ M : Normalizations τ σ, Reversible τ σ M ∧ CutTests τ σ M c := by
  unfold FivePeriods
  simp_rw [cutTests_iff τ σ _ _ hr]

end CatLib.Frobenius.Disk
