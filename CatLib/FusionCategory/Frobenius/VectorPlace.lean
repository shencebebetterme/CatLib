/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 21:45:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdicMatrices

/-! # Transporting vectors and traces through a coefficient place

The semilinear coordinates here use the basis chosen in `matrixPlace».
In particular an intertwining map need only be semilinear over the
specified isomorphism to compare the two traces.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module Matrix

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {V L : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [NormedField L] (κ : ℂ ≃+* L)
local notation "I" => Fin (finrank ℂ V)

variable (V) in
def vectorPlace : V ≃ₛₗ[(κ : ℂ →+* L)] (I → L) where
  toFun v := κ ∘ (Module.finBasis ℂ V).equivFun v
  invFun v := (Module.finBasis ℂ V).equivFun.symm (κ.symm ∘ v)
  left_inv v := by simp [Function.comp_def]
  right_inv v := by
    dsimp only
    rw [LinearEquiv.apply_symm_apply]
    exact funext fun i => κ.apply_symm_apply (v i)
  map_add' v w := by ext i; simp
  map_smul' a v := by ext i; simp

theorem vectorPlace_apply (T : End ℂ V) (v : V) :
    vectorPlace V κ (T v) = (matrixPlace V κ T).mulVec (vectorPlace V κ v) := by
  let b := Module.finBasis ℂ V
  funext i
  change κ.toRingHom ((b.repr (T v)) i) =
    ((LinearMap.toMatrix b b T).map κ.toRingHom *ᵥ κ.toRingHom ∘ (b.repr v)) i
  rw [← RingHom.map_mulVec,LinearMap.toMatrix_mulVec_repr]

theorem continuous_vectorPlace {X : Type} [TopologicalSpace X] (f : X → V) :
    Continuous (fun x => vectorPlace V κ (f x)) ↔ PlaceContinuous κ.toRingHom f := by
  let b := Module.finBasis ℂ V
  constructor
  · intro h
    apply PlaceContinuous.of_tests b.coord
    · intro v e
      apply b.equivFun.injective
      rw [map_zero]
      exact funext e
    · exact continuous_pi_iff.mp h
  · exact fun h => continuous_pi fun i => h (b.coord i)

theorem trace_semilinear {W : Type} [AddCommGroup W] [Module L W]
    (e : V ≃ₛₗ[(κ : ℂ →+* L)] W) (S : End ℂ V) (T : End L W)
    (h : ∀ v, e (S v) = T (e v)) :
    LinearMap.trace L W T = κ (LinearMap.trace ℂ V S) := by
  let b : W ≃ₗ[L] (I → L) := e.symm.trans (vectorPlace V κ)
  have c : b.conj T = Matrix.toLin' (matrixPlace V κ S) := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := (vectorPlace V κ).surjective x
    have a (u : V) : b (e u) = vectorPlace V κ u :=
      congrArg (vectorPlace V κ) (e.symm_apply_apply u)
    change b (T (b.symm (vectorPlace V κ v))) = _
    rw [← a v,b.symm_apply_apply,← h,a,a,vectorPlace_apply]
    rfl
  rw [← LinearMap.trace_conj' T b,c,LinearMap.trace_eq_matrix_trace L (Pi.basisFun L I),
    LinearMap.toMatrix_eq_toMatrix',LinearMap.toMatrix'_toLin',matrixPlace.trace]

end CatLib.Frobenius.External.Companion
