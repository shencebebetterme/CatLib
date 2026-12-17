/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:58:03 +08:00
-/
module

public import CatLib.AlgebraicGeometry.TensorDomain
public import CatLib.TensorCategory.Tannaka.MixedIndependence
public import CatLib.TensorCategory.Tannaka.MixedSignsOver
public import Mathlib.RingTheory.Localization.FractionRing

/-! # Comparing two independent copies of an extension-valued fiber functor

The tensor product of the two scalar fields embeds in the mixed
algebra. It remains embedded after killing the nil ideal of odd
coefficients. A prime disjoint from its nonzero elements gives a
character with independent source and target field embeddings.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient
open CategoryTheory Limits MonoidalCategory Module Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace Mixed
open Tannaka
universe u
open scoped IsMulCommutative

/-- Killing the odd ideal preserves an embedded integral algebra.
Pass to a prime avoiding all its nonzero elements at once. -/
theorem character_preserving {A : Type u} [Ring A] {R : Type*} [CommRing R] [IsDomain R]
    (K : Type*) [Field K] [NeZero (2 : K)] [Algebra K A]
    (s : SignedCoefficients A) (f : R →+* A) (inj : Function.Injective f) :
    ∃ (Ω : Type u) (_ : Field Ω) (χ : A →+* Ω), Function.Injective (χ.comp f) := by
  let := s.commutative_reduction (k := K)
  let Q := A ⧸ sandwichIdeal A
  let p : A →+* Q := Ideal.Quotient.mk _
  let g := p.comp f
  have hg : Function.Injective g := by
    refine (injective_iff_map_eq_zero _).mpr fun r hr => ?_
    have h : IsNilpotent (f r) := nilpotent_of_mem_sandwichIdeal
      (Ideal.Quotient.eq_zero_iff_mem.mp hr)
    exact IsNilpotent.eq_zero ((IsNilpotent.map_iff inj).mp h)
  let S := (⊥ : Ideal R).primeCompl.map g
  have hd : Disjoint ((⊥ : Ideal Q) : Set Q) S := by
    apply Set.disjoint_left.mpr
    rintro _ h ⟨r,hr,rfl⟩
    exact hr (hg ((Ideal.mem_bot.mp h).trans (map_zero g).symm))
  obtain ⟨I,hi,_,disj⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal Q) S hd
  let q := Ideal.Quotient.mk I
  have hiq : Function.Injective (q.comp g) := by
    refine (injective_iff_map_eq_zero _).mpr fun r hr => ?_
    by_contra e
    exact Set.disjoint_left.mp disj (Ideal.Quotient.eq_zero_iff_mem.mp hr) ⟨r,e,rfl⟩
  let α := algebraMap (Q ⧸ I) (FractionRing (Q ⧸ I))
  exact ⟨_,inferInstance,(α.comp q).comp p,(IsFractionRing.injective _ _).comp hiq⟩

variable {K : Type u} [Field K] {C : Type*} [Category* C] [MonoidalCategory C]
    (F G : C ⥤ ModuleCat.{u} K) [F.Monoidal] [G.Monoidal] [HasColimit (mixedDual F G)]
    [EssentiallySmall.{u} C] [Abelian C] [PreservesFiniteLimits F] [F.Additive] [G.Additive]
variable (k : Type*) [Field k] [Algebra k K] [Linear k C] [F.Linear k] [G.Linear k]

/-- The two actions together. The first copy acts on vectors and
the second on covectors. -/
def scalarPair : K ⊗[k] K →+* Mixed F G := by
  let := Algebra.compHom (Mixed F G) (algebraMap k K)
  let a : K →ₐ[k] Mixed F G := { source F G with commutes' := source_ground F G k }
  let b : K →ₐ[k] Mixed F G := { algebraMap K (Mixed F G) with commutes' := fun _ => rfl }
  exact (Algebra.TensorProduct.lift a b (fun x y => (Algebra.commutes y (a x)).symm)).toRingHom

theorem scalarPair_tmul (a b : K) :
    scalarPair F G k (a ⊗ₜ[k] b) = b • source F G a := by
  change source F G a * algebraMap K _ b = _
  rw [Algebra.smul_def,Algebra.commutes b _]

variable [IsAlgClosed k] [LocallyFinite k C] [Simple (𝟙_ C)] [PreservesFiniteColimits G]

theorem scalarPair_injective : Function.Injective (scalarPair F G k) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro t h
  obtain ⟨n,b,y,hb,rfl⟩ := Affine.tensor_expansion t
  simp only [map_sum,scalarPair_tmul] at h
  have z := Fintype.linearIndependent_iff.mp (source_independent F G k b hb) y h
  simp [z]

variable [BraidedCategory C] [NeZero (2 : K)] {z : TensorAut F} {t : TensorAut G}

/-- A field-valued character inducing linearly disjoint scalar embeddings. -/
theorem generic_character (hF : IsSuperFiberFunctorOver k F z)
    (hG : IsSuperFiberFunctorOver k G t) :
    ∃ (Ω : Type u) (_ : Field Ω) (χ : Mixed F G →+* Ω),
      Function.Injective (χ.comp (scalarPair F G k)) := by
  let := Affine.tensor_isDomain k K K
  exact character_preserving K (signedOver hF hG) _ (scalarPair_injective F G k)

end Mixed
end CatLib.MatrixCoefficient
