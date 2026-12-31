/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:33:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PartialEvaluations

/-! # Pole bounds from the coefficients of a product over conjugates -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Axis

open Arrangement

variable {J k K E : Type} [Field k] [Field K] [Algebra k K] [Field E]
    {p : ℕ} {z : J → K} {a : (J → Fin p) → K} {U : Finset J}
    {S : Finset (J → Fin p)} {D : Subring K} {L : IntermediateField k K}

open Polynomial

variable {I R T : Type} [Fintype I] [CommRing R] [CommRing T]

def symmetric (a : I → R) (j : ℕ) := (∏ i, (X - C (a i))).coeff j

theorem symmetric_map (h : R →+* T) (a : I → R) (j : ℕ) :
    h (symmetric a j) = symmetric (h ∘ a) j := by
  simp [symmetric,← coeff_map,Polynomial.map_prod]

theorem PartialMap.symmetric_val (f : PartialMap K E) {v : I → K}
    (m : ∀ i, v i ∈ f.dom) (j : ℕ) :
    symmetric v j ∈ f.dom ∧ f.val (symmetric v j) = symmetric (f.val ∘ v) j := by
  let u (i) : f.dom := ⟨v i,m i⟩
  have e : f.dom.subtype (symmetric u j) = symmetric v j := symmetric_map f.dom.subtype u j
  rw [← e,Subring.subtype_apply]
  refine ⟨Subtype.property _,?_⟩
  rw [f.on_mem (symmetric u j).2,symmetric_map f.hom]
  exact congrArg (fun w => symmetric w j) (funext fun i => (f.on_mem (m i)).symm)

theorem symmetric_bound {B : Subring E} {d : E} (m : d ∈ B) (v : I → E)
    (bound : ∀ i, d * v i ∈ B) (j : ℕ) : d ^ Fintype.card I * symmetric v j ∈ B := by
  let P := ∏ i, (C (⟨d,m⟩ : B) * X - C (⟨_,bound i⟩ : B))
  have e : P.map B.subtype = C (d ^ Fintype.card I) * ∏ i, (X - C (v i)) := by
    rw [map_pow,← Finset.card_univ,← Finset.prod_const,← Finset.prod_mul_distrib]
    unfold P
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [mul_sub]
  unfold symmetric
  rw [← coeff_C_mul,← e,coeff_map]
  exact Subtype.property _

theorem integral_of_symmetric (v : I → K) (i : I)
    (h : ∀ j, symmetric v j ∈ D) : IsIntegral D (v i) := by
  let P := ∏ i, (X - C (v i))
  have lift : P ∈ lifts D.subtype := (lifts_iff_coeff_lifts _).mpr
    (fun j => ⟨⟨_,h j⟩,rfl⟩)
  have mon : P.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  obtain ⟨Q,e,_,m⟩ := lifts_and_natDegree_eq_and_monic lift mon
  refine ⟨Q,m,?_⟩
  rw [← eval_map,show Q.map (algebraMap D K) = P from e]
  unfold P
  rw [eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [eval_sub,eval_X,eval_C,sub_self])

open MulAction

theorem conjugates {F : IntermediateField k K} [Algebra F L] [IsScalarTower F L K]
    [FiniteDimensional F L] [IsGalois F L] [IsAlgClosed K] [Algebra.IsAlgebraic F K]
    {x : K} (m : x ∈ L) :
    ∃ (I : Type) (_ : Fintype I) (g : I → Gal(K/F)) (i : I), g i x = x ∧
      ∀ j, symmetric (fun t => g t x) j ∈ F := by
  let O := orbit (Gal(K/F)) x
  let y : L := ⟨x,m⟩
  have fin : O.Finite := (finite_range (fun g : Gal(L/F) => (g y).val)).subset (by
    intro v hv
    obtain ⟨g,rfl⟩ := mem_orbit_iff.mp hv
    exact ⟨g.restrictNormal L,g.restrictNormal_commutes L y⟩)
  let _ := fin.fintype
  have e (t : O) : ∃ g : Gal(K/F), g x = t.val := mem_orbit_iff.mp t.2
  choose g hg using e
  refine ⟨O,inferInstance,g,⟨x,mem_orbit_self x⟩,hg _,fun j => ?_⟩
  simp_rw [hg]
  let a : O → L := fun i => ⟨i.val,hg i ▸ layer_stable (g i) m⟩
  have eq : algebraMap L K (symmetric a j) = symmetric (fun i : O => i.val) j :=
    symmetric_map _ _ _
  apply layer_fixed (L := L) (F := F)
  · rw [← eq]
    exact Subtype.property _
  intro h
  change h.toRingHom (symmetric _ _) = _
  rw [symmetric_map]
  unfold symmetric
  exact congrArg (fun P : K[X] => P.coeff j)
    (Fintype.prod_equiv (MulAction.toPerm h) _ _ (fun _ => rfl))

end Axis

end CatLib.Frobenius.External.Companion.Specialization
