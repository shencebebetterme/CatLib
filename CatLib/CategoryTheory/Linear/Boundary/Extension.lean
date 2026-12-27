/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R715.
-/
module

public import CatLib.CategoryTheory.Linear.AdjoinPoint
public import CatLib.CategoryTheory.Linear.Boundary.Basic
public import CatLib.RingTheory.Frobenius.Points
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Extending a boundary theory at a missing point

The trace on the new object of the boundary category is a square root of
the Frobenius weight. This yields the support criterion for maximality.
-/

@[expose] public section
noncomputable section
open CategoryTheory Module Frobenius
namespace CatLib

universe u v w
variable {k : Type} [Field k] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
  {C : Type w} [CommRing C] [Algebra k C] [FiniteDimensional k C] {θC : C →ₗ[k] k}

namespace AdjoinPoint
/-- The traces of the enlarged category, `t` on the new object. -/
noncomputable def pointForm (θ : ∀ a : B, (a ⟶ a) →ₗ[k] k) (t : k) :
    ∀ x : AdjoinPoint k B, (x ⟶ x) →ₗ[k] k
  | ⟨some a⟩ => θ a
  | ⟨none⟩ => t • (ULift.moduleEquiv (R := k) (M := k)).toLinearMap

/-- The bulk-boundary maps of the enlarged category, the character `χ` on the new object. -/
noncomputable def unit (ι : ∀ a : B, C →ₗ[k] (a ⟶ a)) (χ : C →ₐ[k] k) :
    ∀ x : AdjoinPoint k B, C →ₗ[k] (x ⟶ x)
  | ⟨some a⟩ => ι a
  | ⟨none⟩ => (ULift.moduleEquiv (R := k) (M := k)).symm.toLinearMap ∘ₗ χ.toLinearMap

/-- The adjoints in the enlarged category, the multiples of `e` on the new object. -/
noncomputable def adjointMap (adj : ∀ a : B, (a ⟶ a) →ₗ[k] C) (e : C) :
    ∀ x : AdjoinPoint k B, (x ⟶ x) →ₗ[k] C
  | ⟨some a⟩ => adj a
  | ⟨none⟩ => LinearMap.smulRight (ULift.moduleEquiv (R := k) (M := k)).toLinearMap e

variable {X : Type*} [DecidableEq X] (φ : C ≃ₐ[k] (X → k))

/-- If no object of `B` is supported at the point `i`, adjoining an object with trace `t`, where
`t * t` is the weight of `i`, gives boundary conditions again. -/
def extend (H : BoundaryTheory θC B) {i : X}
    (hi : ∀ b, H.ι b (φ.symm (Pi.single i 1)) = 0) {t : k}
    (ht : t * t = θC (φ.symm (Pi.single i 1))) :
    BoundaryTheory θC (AdjoinPoint k B) := by
  have hw := weight_ne_zero φ H.bulk_nondegenerate i
  have ht0 : t ≠ 0 := fun h => hw (by rw [← ht, h, zero_mul])
  have hvan : ∀ (b : B) c, H.ι b (c * φ.symm (Pi.single i 1)) = 0 := fun b c => by
    rw [H.map_mul, hi, Limits.comp_zero]
  refine ⟨pointForm H.θ t,
    unit H.ι ((Pi.evalAlgHom k (fun _ : X => k) i).comp φ.toAlgHom),
    adjointMap H.adj ((t / θC (φ.symm (Pi.single i 1))) • φ.symm (Pi.single i 1)),
    H.bulk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_ | a⟩ ⟨_ | b⟩
    · exact inferInstanceAs (FiniteDimensional k (ULift.{v} k))
    · exact inferInstanceAs (FiniteDimensional k PUnit.{v + 1})
    · exact inferInstanceAs (FiniteDimensional k PUnit.{v + 1})
    · exact H.finite a b
  · rintro ⟨_ | a⟩ ⟨_ | b⟩ ψ φ'
    · exact congrArg (t * ·) (mul_comm ψ.down φ'.down)
    · exact (map_zero _).trans (map_zero _).symm
    · exact (map_zero _).trans (map_zero _).symm
    · exact H.cyclic a b ψ φ'
  · rintro ⟨_ | a⟩ ⟨_ | b⟩ ψ hψ
    · refine ULift.ext (?_ : ψ.down = 0)
      have h : t * (ψ.down * 1) = 0 := hψ ⟨1⟩
      simpa [ht0] using h
    · rfl
    · rfl
    · exact H.nondegenerate a b ψ hψ
  · rintro ⟨_ | a⟩
    · exact ULift.ext (congrFun (map_one φ) i)
    · exact H.map_one a
  · rintro ⟨_ | a⟩ c d
    · exact ULift.ext (congrFun (map_mul φ c d) i)
    · exact H.map_mul a c d
  · rintro ⟨_ | a⟩ ⟨_ | b⟩ c ψ
    · exact ULift.ext (mul_comm _ _)
    · rfl
    · rfl
    · exact H.central a b c ψ
  · rintro ⟨_ | a⟩ ψ c
    · show θC ((ψ.down • (t / _) • φ.symm (Pi.single i 1)) * c) = t * (ψ.down * φ c i)
      rw [smul_smul, smul_mul_assoc, mul_comm _ c, mul_symm_single, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul]
      field_simp
    · exact H.adjoint a ψ c
  · rintro ⟨_ | a⟩ ⟨_ | b⟩ n ψ ψ' hd χ
    · have hn : n = 1 := by
        rw [← Fintype.card_fin n, ← finrank_eq_card_basis ψ]
        exact (LinearEquiv.finrank_eq (ULift.moduleEquiv (R := k) (M := k))).trans
          (finrank_self k)
      subst hn
      have h : t * ((ψ' 0).down * (ψ 0).down) = 1 := (hd 0 0).trans (by simp)
      rw [Fin.sum_univ_one]
      refine ULift.ext ?_
      show (ψ' 0).down * (χ.down * (ψ 0).down) =
        φ (χ.down • (t / θC (φ.symm (Pi.single i 1))) • φ.symm (Pi.single i 1)) i
      rw [map_smul, map_smul, AlgEquiv.apply_symm_apply, ← ht]
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      field_simp
      linear_combination χ.down * h
    · refine (Finset.sum_eq_zero fun μ _ => rfl).trans (Eq.symm ?_)
      show H.ι b (χ.down • (t / θC (φ.symm (Pi.single i 1))) • φ.symm (Pi.single i 1)) = 0
      rw [map_smul, map_smul, hi, smul_zero, smul_zero]
    · refine (Finset.sum_eq_zero fun μ _ => rfl).trans (Eq.symm ?_)
      refine ULift.ext ?_
      show φ (H.adj a χ) i = 0
      have h : θC (H.adj a χ * φ.symm (Pi.single i 1)) = 0 := by
        rw [H.adjoint, hi, Limits.comp_zero, map_zero]
      rw [mul_symm_single, map_smul, smul_eq_mul] at h
      exact (mul_eq_zero.1 h).resolve_right hw
    · exact H.cardy a b n ψ ψ' hd χ

end AdjoinPoint

/-- A maximal boundary theory sees each of the factors of a split bulk algebra. -/
theorem BoundaryTheory.IsMaximal.support [IsAlgClosed k] {H : BoundaryTheory θC B}
    (hH : H.IsMaximal) {X : Type*} [DecidableEq X] (φ : C ≃ₐ[k] (X → k)) (i : X) :
    ∃ b, H.ι b (φ.symm (Pi.single i 1)) ≠ 0 := by
  by_contra! hi
  obtain ⟨t, ht⟩ := IsAlgClosed.isSquare (θC (φ.symm (Pi.single i 1)))
  have := hH.essSurj_of_isRestriction _ (AdjoinPoint.extend φ H hi ht.symm)
    (AdjoinPoint.inclusion k B) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨b, ⟨e⟩⟩ := this.mem_essImage (⟨none⟩ : AdjoinPoint k B)
  exact (AdjoinPoint.isEmpty_iso (k := k) b).false e.symm

end CatLib
