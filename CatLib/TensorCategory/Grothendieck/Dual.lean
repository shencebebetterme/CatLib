/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.SimpleDualPermutation
public import CatLib.CategoryTheory.ShortExactAdditive
public import CatLib.TensorCategory.Grothendieck.Transitive
public import CatLib.CategoryTheory.Semisimple.Projective
public import CatLib.TensorCategory.SimpleDual

@[expose] public section
open CatLib
/-! # Frobenius–Perron dimensions of dual objects -/

namespace CatLib.GrothendieckRing

open CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module ZPlusRingB Pivotal

universe w v u

section Fusion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [AdmitsFusion k C] {ι : Type*} (b : Basis ι ℤ (GrothendieckRing C))
  (hb : Set.range b = simpleClasses C)

include k hb

/-- **An object and its dual have the same Frobenius–Perron dimension.** In a fusion category
whose Grothendieck ring has a basis formed by the classes of the simple objects, if `Y` is a
dual of `X` then the largest non-negative real eigenvalues of left multiplication by `[X]` and
by `[Y]` coincide. -/
theorem perronEigenvalue_mk_eq_of_exactPairing (X Y : C) [p : ExactPairing X Y] :
    perronEigenvalue (of Y : GrothendieckRing C) = perronEigenvalue (of X) := by
  have hfin := finite_of_isFusion k b hb
  have hZ := isZPlusBasis_of_isFusion k b hb
  have hT := isTransitiveZPlusRing_of_isFusion k b hb
  have hmp := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have hsimple : ∀ (Z Z' : C) [ExactPairing Z Z'] [Simple Z], Simple Z' := fun Z Z' =>
    AdmitsMultitensor.simple_of_exactPairing k Z Z'
  have hFP := perronEigenvalue_mk_eq_FPdim k b hb
  obtain ⟨r⟩ := AdmitsMultitensor.hasDuals (k := k) (C := C)
  let := AdmitsLocallyFinite.toAbelian k C
  let := AdmitsMultitensor.withDuals k C
  let σ : GrothendieckRing C →+ GrothendieckRing C :=
    (MulOpposite.opAddEquiv (α := GrothendieckRing C)).symm.toAddMonoidHom.comp
      (dualHom (C := C) k).toAddMonoidHom
  have hσ : ∀ x, σ x = MulOpposite.unop (dualHom k x) := fun x => rfl
  have hσmk : ∀ Z : C, σ (of Z) = of (Zᘁ : C) := fun Z => by
    rw [hσ, dualHom_of, MulOpposite.unop_op]
  have h1 : σ 1 = 1 := by rw [hσ, map_one, MulOpposite.unop_one]
  have hmul : ∀ x y, σ (x * y) = σ y * σ x := fun x y => by
    rw [hσ, hσ, hσ, map_mul, MulOpposite.unop_mul]
  have hbasis : ∀ i, ∃ j, σ (b i) = b j := fun i => by
    obtain ⟨Z, hZs, hZ'⟩ : b i ∈ simpleClasses C := hb ▸ Set.mem_range_self i
    have : (of (Zᘁ : C) : GrothendieckRing C) ∈ Set.range b :=
      hb ▸ ⟨Zᘁ, hsimple Z Zᘁ, rfl⟩
    obtain ⟨j, hj⟩ := this
    exact ⟨j, by rw [hZ', hσmk, hj]⟩
  have h := FPdim_antiHom b hZ hT σ h1 hmul hbasis (of X)
  rw [hσmk] at h
  rw [hFP, hFP, of_iso (rightDualIso p (inferInstance : ExactPairing X (Xᘁ : C))), h]

end Fusion

end CatLib.GrothendieckRing
