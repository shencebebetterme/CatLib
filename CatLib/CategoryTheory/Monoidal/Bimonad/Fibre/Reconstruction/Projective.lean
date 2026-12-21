/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:27:53 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Fibre.Reconstruction.Bimodules
public import CatLib.CategoryTheory.Abelian.FiniteWattsClosure

/-! # Reconstruction and restriction to bimodules projective on either side -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Fibre
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open MonoidalCategory
universe u v

open FiniteEilenbergWatts
variable (k R : Type u) [Field k] [Ring R] [Algebra k R] [FiniteDimensional k R]
    [IsNoetherianRing R]

attribute [local instance] bimoduleAbelian

variable {k R} {C : Type*} [Category.{u} C] [FiniteTensorCategory k C]
    (U : C ⥤ FiniteBimodule k R) [U.Monoidal] [Nontrivial R] [U.Additive] [U.Linear k]
    [PreservesFiniteLimits U] [PreservesFiniteColimits U]

/-- Theorem 9.4. The projective subcategory means projectivity separately
on the left and on the right. Fusion also holds on all finite bimodules. -/
theorem reconstruction : ∃ (L : FiniteBimodule k R ⥤ C) (a : L ⊣ U),
    Reconstructs k U a ∧
    ∃ h : ∀ M : a.toMonad.Algebra, projectives k R M.A,
      letI := a.leftAdjointOplaxMonoidal
      letI := TensorFunctor.additiveMonad a
      letI := TensorFunctor.linearMonad a k
      let S := Cut.restrict h
      LeftFusionInvertible S ∧ RightFusionInvertible S ∧
      S.toFunctor.Linear k ∧ (Cut.extend h).Linear k ∧ Nonempty (Cut.extend h).Monoidal ∧
      Cut.extend h ⋙ Cut.cut h = 𝟭 _ ∧ Cut.cut h ⋙ Cut.extend h = 𝟭 _ := by
  obtain ⟨L,a,p,q⟩ := bimodules U
  let h : ∀ M : a.toMonad.Algebra, projectives k R M.A := q
  let := a.leftAdjointOplaxMonoidal
  let := TensorFunctor.additiveMonad a
  let := TensorFunctor.linearMonad a k
  obtain ⟨l,r⟩ := Cut.hopf h p.1 p.2.1
  exact ⟨L,a,p,h,l,r,Cut.linear h k,Cut.extend_linear h k,⟨Cut.monoidal h⟩,Cut.strict h⟩

end CatLib.Bimonad.Fibre
