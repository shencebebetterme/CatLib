/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:11:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.HochschildComparison
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.Abel

/-!
# Degree-three comparison and the period obstruction

We use the actual comparison map from the ordinary Hochschild chains of
the invariant algebra. As in §§3–4 of Hexagon 2612.01644v2, surjectivity on
degree-three homology and the two vanishings of Lemma 4.3 suffice for
factorization through the boundary. It suffices to lift the classes of
cycles selected by a linear map, such as projection to a single content.
These liftings remain hypotheses for the finite algebra object under
consideration. Eventual multigraded surjectivity is not asserted here.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild
open CategoryTheory MonoidalCategory MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

section Extension

variable {k : Type*} [Field k] {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]

/-- A linear functional annihilating the kernel factors through the given map. -/
theorem factors_of_ker_le (d : V →ₗ[k] W) (ξ : V →ₗ[k] k)
    (h : LinearMap.ker d ≤ LinearMap.ker ξ) :
    ∃ φ : W →ₗ[k] k, ξ = φ.comp d := by
  let e := d.quotKerEquivRange
  let ψ := ((LinearMap.ker d).liftQ ξ h).comp e.symm.toLinearMap
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend ψ
  refine ⟨φ, LinearMap.ext fun x => ?_⟩
  have he := LinearMap.congr_fun hφ (e (Submodule.Quotient.mk x))
  change ξ x = φ ((e (Submodule.Quotient.mk x)).val)
  change φ ((e (Submodule.Quotient.mk x)).val) =
    (LinearMap.ker d).liftQ ξ h (e.symm (e (Submodule.Quotient.mk x))) at he
  rw [LinearEquiv.symm_apply_apply, Submodule.liftQ_apply] at he
  exact he.symm

end Extension

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (p : PivotalStructure C) (B : C) [MonObj B] [Preadditive C] [MonoidalPreadditive C]
    (k : Type*) [Field k] [Linear k C] [MonoidalLinear k C]

abbrev cycles := LinearMap.ker (boundaryThree p B k)
abbrev ordinaryCycles := LinearMap.ker (ordinaryThree B k)

local instance ordinaryCycleGroup : AddCommGroup (ordinaryCycles B k) :=
  Submodule.addCommGroup (M := OrdinaryThree B k) (ordinaryCycles B k)

/-- Boundaries viewed inside the subspace of invariant cycles. -/
def boundaries : Submodule k (cycles p B k) :=
  (LinearMap.range (boundaryFour p B k)).comap (cycles p B k).subtype

/-- Boundaries viewed inside the subspace of ordinary cycles. -/
def ordinaryBoundaries : Submodule k (ordinaryCycles B k) :=
  (LinearMap.range (ordinaryFour B k)).comap (ordinaryCycles B k).subtype

abbrev HomologyThree := (cycles p B k) ⧸ boundaries p B k
abbrev OrdinaryHomologyThree := (ordinaryCycles B k) ⧸ ordinaryBoundaries B k

/-- The comparison on cycles, using compatibility in degree three. -/
def compareCycles : ordinaryCycles B k →ₗ[k] cycles p B k :=
  (compareThree B k).restrict (by
    intro x hx
    change ordinaryThree B k x = 0 at hx
    change ((boundaryThree p B k).comp (compareThree B k)) x = 0
    rw [compareThree_boundary, LinearMap.comp_apply, hx, map_zero])

/-- Comparison from ordinary third Hochschild homology of the invariant algebra
to third homology of the invariant chains. -/
def compareHomologyThree : OrdinaryHomologyThree B k →ₗ[k] HomologyThree p B k :=
  (ordinaryBoundaries B k).mapQ (boundaries p B k) (compareCycles p B k) (by
    intro x hx
    change x.val ∈ LinearMap.range (ordinaryFour B k) at hx
    change compareThree B k x.val ∈ LinearMap.range (boundaryFour p B k)
    obtain ⟨y, hy⟩ := hx
    refine ⟨compareFour B k y, ?_⟩
    change ((boundaryFour p B k).comp (compareFour B k)) y = _
    rw [compareFour_boundary, LinearMap.comp_apply, hy])

/-- Lift an invariant cycle modulo a genuine boundary. -/
theorem exists_ordinary_representative (z : cycles p B k)
    (hs : Submodule.Quotient.mk z ∈ LinearMap.range (compareHomologyThree p B k)) :
    ∃ x : ordinaryCycles B k, ∃ y : ChainsFour B,
      z.val - compareThree B k x.val = boundaryFour p B k y := by
  obtain ⟨q, hq⟩ := hs
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (ordinaryBoundaries B k) q
  rw [compareHomologyThree, Submodule.mapQ_apply] at hq
  have hz := (Submodule.Quotient.eq (boundaries p B k)).mp hq.symm
  change z.val - compareThree B k x.val ∈ LinearMap.range (boundaryFour p B k) at hz
  obtain ⟨y, hy⟩ := hz
  exact ⟨x, y, hy.symm⟩

omit [RightRigidCategory C] [MonObj B] in
/-- The two vanishings on the ordinary comparison and on individual tensors
of four invariant vectors are equivalent. -/
theorem vanishes_on_ordinary_iff (ξ : ChainsThree B →ₗ[k] k) :
    ξ.comp (compareThree B k) = 0 ↔
      ∀ a b c d : 𝟙_ C ⟶ B, ξ (pair (pair (pair a b) c) d) = 0 := by
  constructor
  · intro h a b c d
    open TensorProduct in
      exact LinearMap.congr_fun h ((((a ⊗ₜ[k] b) ⊗ₜ[k] c) ⊗ₜ[k] d))
  · intro h
    ext a b c d
    exact h a b c d

/-- The signed pentagon identity on arbitrary five-slot invariants is
equivalent to annihilating the entire space of degree-three boundaries. -/
theorem vanishes_on_boundaries_iff (ξ : ChainsThree B →ₗ[k] k) :
    ξ.comp (boundaryFour p B k) = 0 ↔ ∀ f : ChainsFour B,
      ξ (f ≫ μ[B] ▷ B ▷ B ▷ B) - ξ (f ≫ right B B ▷ B ▷ B) +
      ξ (f ≫ right B (B ⊗ B) ▷ B) - ξ (f ≫ right B ((B ⊗ B) ⊗ B)) +
      ξ (cyclic B p (extend B (extend B (extend B μ[B]))) f) = 0 := by
  rw [LinearMap.ext_iff]
  simp [boundaryFour, b₄]

/-- The linear step of §4.4 with comparison only on the cycles selected by
`P`. For a period supported in one content, `P` may be projection to it. -/
theorem period_factors_supported (P : cycles p B k →ₗ[k] cycles p B k)
    (hs : ∀ z, Submodule.Quotient.mk (P z) ∈ LinearMap.range (compareHomologyThree p B k))
    (ξ : ChainsThree B →ₗ[k] k) (h₄ : ξ.comp (boundaryFour p B k) = 0)
    (hR : ξ.comp (compareThree B k) = 0)
    (hsupport : ∀ z : cycles p B k, ξ (P z) = ξ z) :
    ∃ φ : (𝟙_ C ⟶ (B ⊗ B) ⊗ B) →ₗ[k] k, ξ = φ.comp (boundaryThree p B k) := by
  apply factors_of_ker_le
  intro z hz
  obtain ⟨x, y, hy⟩ := exists_ordinary_representative p B k _ (hs ⟨z, hz⟩)
  have he := congrArg ξ hy
  rw [map_sub, ← LinearMap.comp_apply, ← LinearMap.comp_apply, hR, h₄,
    LinearMap.zero_apply, LinearMap.zero_apply, sub_zero, hsupport] at he
  exact he

/-- In particular, global surjectivity on homology suffices. -/
theorem period_factors (hs : Function.Surjective (compareHomologyThree p B k))
    (ξ : ChainsThree B →ₗ[k] k) (h₄ : ξ.comp (boundaryFour p B k) = 0)
    (hR : ξ.comp (compareThree B k) = 0) :
    ∃ φ : (𝟙_ C ⟶ (B ⊗ B) ⊗ B) →ₗ[k] k, ξ = φ.comp (boundaryThree p B k) :=
  period_factors_supported p B k LinearMap.id (fun _ => hs _) ξ h₄ hR (fun _ => rfl)

/-- The two endpoint sums in §4.4, with the cyclic pair crossing the cut. -/
theorem period_endpoints (ξ : ChainsThree B →ₗ[k] k)
    (h : ∃ φ : (𝟙_ C ⟶ (B ⊗ B) ⊗ B) →ₗ[k] k, ξ = φ.comp (boundaryThree p B k)) :
    ∃ φ : (𝟙_ C ⟶ (B ⊗ B) ⊗ B) →ₗ[k] k, ∀ f : ChainsThree B,
      ξ f = (φ (f ≫ μ[B] ▷ B ▷ B) + φ (f ≫ right B (B ⊗ B))) -
        (φ (f ≫ right B B ▷ B) + φ (cyclic B p (extend B (extend B μ[B])) f)) := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ, fun f => ?_⟩
  rw [hφ, LinearMap.comp_apply]
  change φ (b₃ p B f) = _
  simp only [b₃, map_sub, map_add]
  abel

end CatLib.Frobenius.Hochschild
