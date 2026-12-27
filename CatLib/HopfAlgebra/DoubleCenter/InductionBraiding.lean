/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The braiding of the modules over the monad of induction to a quasitriangular Hopf algebra.
-/
public import CatLib.HopfAlgebra.DoubleCenter.InductionMonad
public import CatLib.HopfAlgebra.DoubleCenter.InductionHopf
import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Pair.Strict

@[expose] public section
/-!
# The braided category of modules over `X ↦ B ⊗_A X`

For a morphism `φ : A → B` of bialgebras into a finite-dimensional quasitriangular Hopf algebra
`(B, R)`, the braiding of representations of `B` is a braiding of the modules over the induction
monad, given by `(s ⊗ r) R_{M,N}` for the induced family `R_{M,N}`, and the comparison functor is
braided with identity coherence maps.

## Main results

* `Hopf.FDRep.inducedRMatrix_action`: `(s ⊗ r) R_{M,N}` is the braiding of representations.
* `Hopf.FDRep.inductionMatrix`: the invertible R-matrix and its induced braiding on modules.
* `Hopf.FDRep.exists_comparison_braided`: the comparison functor is braided.
-/

universe u v

open TensorProduct

namespace Hopf.FDRep

open CategoryTheory MonoidalCategory CatLib CatLib.Bimonad CatLib.HopfDouble
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k : Type u} {A : Type v} {B : Type u} [Field k] [Ring A] [Bialgebra k A] [Ring B]
  [HopfAlgebra k B] [FiniteDimensional k B] {φ : A →ₐc[k] B} {R : B ⊗[k] B}

/-- The induced family followed by two actions is the braiding of the representations of `B`. -/
theorem inducedRMatrix_action (hR : IsUniversalRMatrix k R) (M N : (inductionMonad φ).Algebra) :
    (inducedRMatrix φ hR M.A N.A ≫ (N.a ⊗ₘ M.a)).1 =
      braidMap R (algebraRho M) (algebraRho N) := by
  refine TensorProduct.ext' fun m n => ?_
  refine (LinearMap.congr_fun
    (braidMap_natural R (isRepHom_action M) (isRepHom_action N)).symm
    (inducedMk (φ : A →ₐ[k] B) M.A 1 m ⊗ₜ[k] inducedMk (φ : A →ₐ[k] B) N.A 1 n)).trans ?_
  refine congrArg (braidMap R (algebraRho M) (algebraRho N)) ?_
  exact congrArg₂ (· ⊗ₜ[k] ·) (LinearMap.congr_fun (congrArg Subtype.val M.unit) m)
    (LinearMap.congr_fun (congrArg Subtype.val N.unit) n)

/-- The exchange of the induction adjunction is invertible on all modules,
including when the domain bialgebra has no antipode. -/
noncomputable def inductionMatrix (φ : A →ₐc[k] B) (hR : IsUniversalRMatrix k R) :
    RMatrix (inductionMonad φ) := by
  letI := braidedCategory hR
  exact (induceAdjunction (φ : A →ₐ[k] B)).braidingMatrix

theorem inductionMatrix_app (φ : A →ₐc[k] B) (hR : IsUniversalRMatrix k R) (X Y : FDRep k A) :
    (inductionMatrix φ hR).R.app X Y = inducedRMatrix φ hR X Y := rfl

theorem inductionMatrix_normalized (φ : A →ₐc[k] B) (hR : IsUniversalRMatrix k R) :
    (inductionMatrix φ hR).R.Normalized :=
  (inductionMatrix φ hR).normalized

/-- On underlying representations, the exchange acts through the universal R-matrix. -/
noncomputable def algebraBraidingIso (hR : IsUniversalRMatrix k R)
    (M N : (inductionMonad φ).Algebra) : M.A ⊗ N.A ≅ N.A ⊗ M.A :=
  (inductionMonad φ).forget.mapIso ((inductionMatrix φ hR).braiding.braiding M N)

theorem algebraBraidingIso_hom (hR : IsUniversalRMatrix k R)
    (M N : (inductionMonad φ).Algebra) :
    (algebraBraidingIso hR M N).hom.1 = braidMap R (algebraRho M) (algebraRho N) :=
  inducedRMatrix_action hR M N

/-- The comparison uses the monoidal structure of the induction adjunction. -/
theorem exists_comparison_braided (hR : IsUniversalRMatrix k R) :
    letI := braidedCategory hR
    letI := (inductionMatrix φ hR).braiding
    let K := (inductionComparison φ).functor
    ∃ _ : K.Braided,
      underlyingMap (Functor.LaxMonoidal.ε K).f = LinearMap.id ∧
        ∀ U V, underlyingMap (Functor.LaxMonoidal.μ K U V).f = LinearMap.id := by
  let := braidedCategory hR
  let := (inductionMatrix φ hR).braiding
  exact ⟨(induceAdjunction (φ : A →ₐ[k] B)).braidedComparison, rfl, fun _ _ => rfl⟩

/-- An intertwining identity forces equality of the actions. -/
private theorem id_intertwiner {V : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]
    {ρ σ : A →ₐ[k] Module.End k V}
    (f : (⟨V, ρ⟩ : FDRep k A) ⟶ (⟨V, σ⟩ : FDRep k A)) (h : f.1 = LinearMap.id) :
    IsIdentityMap f := by
  have he : ρ = σ := by
    ext a x
    have hx := f.2 a
    rw [h] at hx
    exact DFunLike.congr_fun hx x
  subst σ
  exact ⟨rfl, hom_ext h⟩

private theorem id_algebra {C : Type*} [Category* C] {T : Monad C}
    {X Y : T.Algebra} (f : X ⟶ Y) (h : IsIdentityMap f.f) : IsIdentityMap f :=
  let ⟨e, w⟩ := h
  identity_of_separated (Cross.separated T) f e w

/-- On the induction comparison both coherence isomorphisms are identities. -/
theorem inductionComparison_strict (φ : A →ₐc[k] B) (hR : IsUniversalRMatrix k R) :
    letI := braidedCategory hR
    letI := (inductionMatrix φ hR).braiding
    ∃ _ : (inductionComparison φ).functor.Braided, StrictMonoidal (inductionComparison φ).functor := by
  let := braidedCategory hR
  let := (inductionMatrix φ hR).braiding
  obtain ⟨b, hu, ht⟩ := exists_comparison_braided (φ := φ) hR
  exact ⟨b, id_algebra _ (id_intertwiner _ hu),
    fun U V => id_algebra _ (id_intertwiner _ (ht U V))⟩

end Hopf.FDRep
