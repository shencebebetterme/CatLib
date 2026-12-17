/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 17:56:08 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.Branching

/-! # Lemma 10.2, a single branching column

We use the right-hand labels of the decomposition. For the paper's
indexing this means `e i = i*`. The blocks and their twists are explicit
inputs, and no calculation in the module category is assumed.
-/

@[expose] public section
noncomputable section
namespace CatLib.PivotalHeight
open CategoryTheory MonoidalCategory Limits TensorIdentityAut ModularHeight
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- Every pivot corresponds to an actual invertible constituent of the
specified branch. Its square has the slope order and all powers of the
square occur in the vacuum. The proof only needs `w² = 1`. -/
theorem lemma_10_2 {X M D : Witt.Model ℂ} (p : Witt.Product X M D)
    (hx : ∀ V : X.C, IsTensorInvertible V → Nonempty (V ≅ 𝟙_ X.C))
    (R : M.C) [MonObj R] (hR : IsConnectedEtaleAlgebraObject ℂ R)
    (A : D.C) [MonObj A] (hA : IsConnectedEtaleAlgebraObject ℂ A)
    (r : RibbonStructure D.C) {I : Type*} [Fintype I]
    (e : I ≃ SimpleClass (LocalModules R)) (H : I → X.C) (nz : ∀ i, ¬ IsZero (H i))
    (dec : A ≅ ⨁ fun i => p.F.obj (H i) ⊗ p.G.obj (e i).rep.obj.A) :
    letI := LocalModules.braidedFusion ℂ R hR
    letI := (LocalModules.braidedFusion ℂ R hR).rigid
    letI := RightModules.negativeFusion ℂ A hA
    ∀ w : (Skeleton (LocalModules R))ˣ, w ^ 2 = 1 →
      (∀ i, r.θ.hom.app (p.F.obj (H i) ⊗ p.G.obj (e i).rep.obj.A) =
        (((monodromyHom (LocalModules R) w).simpleScalar ℂ (e i) : ℂ)⁻¹) •
          𝟙 (p.F.obj (H i) ⊗ p.G.obj (e i).rep.obj.A)) →
      ∃ E : PivotalStructure (RightModules A) ≃
        {g : (Skeleton M.C)ˣ // Occurs g ((fromSkeleton (LocalModules R)).obj w.val).obj.A},
        (∀ u, slopeOrder u = orderOf ((E u).val ^ 2)) ∧
        ∀ u (k : ℕ), Occurs (((E u).val ^ 2) ^ k) R :=
  ModularHeight.branching p hx R hR A hA r e H nz dec

end CatLib.PivotalHeight
