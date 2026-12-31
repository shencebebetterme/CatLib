/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:26:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.FixedCurve
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.RankAndCardinality

/-! # Polynomial equations separating lifts with a common reduction
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

variable {I : Type} {R S : Type*} [CommRing R] [CommRing S]

abbrev Poly (I : Type) := MvPolynomial I ℤ

def atPoint (x : I → R) : Poly I →+* R :=
  (MvPolynomial.aeval x).toRingHom

@[simp] theorem atPoint_X (x : I → R) (i : I) : atPoint x (.X i) = x i :=
  MvPolynomial.aeval_X _ _

theorem map_at (f : R →+* S) (x : I → R) (p : Poly I) :
    f (atPoint x p) = atPoint (f ∘ x) p := by
  change (f.comp (atPoint x)) p = _
  congr 1
  ext i
  · simp
  · rw [RingHom.comp_apply,atPoint_X,atPoint_X]
    rfl

open Polynomial

def expand {J : Set I} (i : I) (p : Polynomial (Poly J)) : Poly I :=
  p.eval₂ (MvPolynomial.rename (Subtype.val : J → I)).toRingHom (.X i)

theorem at_expand {J : Set I} (x : I → R) (i : I) (p : Polynomial (Poly J)) :
    atPoint x (expand i p) = eval (x i) (p.map (atPoint (x ∘ Subtype.val))) := by
  rw [expand,hom_eval₂,atPoint_X,eval_map]
  congr 1
  exact RingHom.ext fun q => MvPolynomial.aeval_rename _ _ q

theorem simple_root {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [Algebra A ℂ] [FaithfulSMul A ℂ] (z : ℂ) (h : IsAlgebraic A z) :
    ∃ p : Polynomial A, aeval z p = 0 ∧ aeval z (derivative p) ≠ 0 := by
  obtain ⟨p,n,v⟩ := h
  induction p using WellFounded.induction (measure Polynomial.natDegree).wf with
  | h p ih =>
    have u : p.natDegree ≠ 0 := by
      intro e
      rw [eq_C_of_natDegree_eq_zero e,aeval_C] at v
      have z := (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective A ℂ)).mp v
      exact n (by rw [eq_C_of_natDegree_eq_zero e,z,map_zero])
    by_cases w : aeval z (derivative p) = 0
    · exact ih _ (natDegree_derivative_lt u) (mt derivative_eq_zero.mp u) w
    exact ⟨p,v,w⟩

theorem independent_coordinates [Finite I] (x : I → ℂ) :
    ∃ J : Set I, AlgebraicIndepOn ℤ x J ∧
      ∀ i, IsAlgebraic (Algebra.adjoin ℤ (range (x ∘ (Subtype.val : J → I)))) (x i) := by
  let D := {s : Set I | AlgebraicIndepOn ℤ x s}
  have hn : D.Nonempty :=
    ⟨∅,algebraicIndependent_empty_type_iff.mpr (FaithfulSMul.algebraMap_injective ℤ ℂ)⟩
  obtain ⟨J,h,t⟩ := (Set.toFinite D).exists_maximal hn
  refine ⟨J,h,fun i => ?_⟩
  rw [Set.range_comp,Subtype.range_coe]
  by_contra v
  have a := (show AlgebraicIndepOn ℤ x J from h).insert v
  have u : i ∈ J := t a (subset_insert _ _) (mem_insert _ _)
  exact v (isAlgebraic_algebraMap (R := Algebra.adjoin ℤ (x '' J))
    (A := ℂ) ⟨x i, Algebra.subset_adjoin (mem_image_of_mem _ u)⟩)


structure Frame (I : Type) where
  coords : Set I
  eqn : I → Polynomial (Poly coords)

def Frame.rel (F : Frame I) (i : I) : Poly I := expand i (F.eqn i)
def Frame.slope (F : Frame I) (i : I) : Poly I := expand i (derivative (F.eqn i))

theorem frame [Finite I] (x : I → ℂ) :
    ∃ F : Frame I, AlgebraicIndepOn ℤ x F.coords ∧
      (∀ i, atPoint x (F.rel i) = 0) ∧ (∀ i, atPoint x (F.slope i) ≠ 0) := by
  obtain ⟨J,u,v⟩ := independent_coordinates x
  let y := x ∘ (Subtype.val : J → I)
  have a : AlgebraicIndependent ℤ y := u
  let A := Algebra.adjoin ℤ (range y)
  let f : Poly J →+* A := a.aevalEquiv.toRingEquiv.toRingHom
  have e : atPoint y = (algebraMap A ℂ).comp f := by
    exact RingHom.ext fun _ => rfl
  choose p hp np using fun i => simple_root (x i) (v i)
  choose q hq using fun i => Polynomial.map_surjective f a.aevalEquiv.surjective (p i)
  have r (i : I) (g : Polynomial (Poly J)) :
      atPoint x (expand i g) = aeval (x i) (g.map f) := by
    rw [at_expand,e,← Polynomial.map_map,eval_map,aeval_def]
  refine ⟨⟨J,q⟩,u,fun i => ?_,fun i => ?_⟩
  · change atPoint x (expand i (q i)) = 0
    rw [r,hq,hp]
  · change atPoint x (expand i (derivative (q i))) ≠ 0
    rw [r,← derivative_map,hq]
    exact np i
end CatLib.Frobenius.Deformation
