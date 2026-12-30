/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 01:35:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedFrobenius

/-! # Meridian powers in the arithmetic group

Passing from the geometric action to the arithmetic extension preserves
the presentation of the kernel by powers. This allows one to verify
descent on the same meridians as in the geometric comparison.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {P Q G : Type} [Group P] [Group Q] [Group G]
  [TopologicalSpace P] [TopologicalSpace Q] [T2Space Q]
  {φ : P ≃ₜ* P} {ψ : Q ≃ₜ* Q} {s : P →* Q} {D : Set P} {r p e : ℕ} {S : Set G}

namespace ArithmeticAction
variable (A : ArithmeticAction φ) (U : ArithmeticAction ψ)
  (c : Continuous s) (h : ∀ x, s (φ x) = ψ (s x))

theorem induced_onto (u : Function.Surjective s) : Function.Surjective (A.induced U c h) := by
  intro x
  obtain ⟨a,ha⟩ := u (U.left x)
  refine ⟨A.coords.symm (a,U.right x),U.coords.injective ?_⟩
  exact Prod.ext ha rfl

theorem induced_kernel (k : PowerKernel s D r) :
    PowerKernel (A.induced U c h) (A.embed '' D) r := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    rw [← map_pow]
    change U.embed (s (x^r)) = 1
    rw [k.kill x hx,map_one]
  intro x hx
  change A.induced U c h x = 1 at hx
  have a : A.left x ∈ s.ker := congrArg U.left hx
  have b : A.embed (A.left x) = x := A.coords.injective
    (Prod.ext rfl (congrArg U.right hx).symm)
  let T := (fun z => z^r) '' (A.embed '' D)
  have sub : Subgroup.normalClosure ((fun z => z^r) '' D) ≤
      (Subgroup.normalClosure T).comap A.embed := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨z,hz,rfl⟩
    exact Subgroup.subset_normalClosure ⟨A.embed z,⟨z,hz,rfl⟩,(map_pow A.embed z r).symm⟩
  have im : A.embed '' (Subgroup.normalClosure ((fun z => z^r) '' D) : Set P) ⊆
      (Subgroup.normalClosure T : Set A.Total) := image_subset_iff.mpr sub
  exact closure_mono im (image_closure_subset_closure_image A.continuous_embed
    ⟨_,k.generate a,b⟩)

end ArithmeticAction

namespace MarkedFrobenius
variable (M : MarkedFrobenius S r p) (A : M.OpenAction e) (U : M.QuotientAction e)

theorem push_onto : Function.Surjective (M.push A U) :=
  A.induced_onto U _ _ M.onto

theorem push_kernel : PowerKernel (M.push A U) (A.embed '' (mark G p '' S)) r :=
  A.induced_kernel U _ _ M.kernel

end MarkedFrobenius

end CatLib.Frobenius.External.Companion
