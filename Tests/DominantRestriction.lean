/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:37:52 +08:00
-/
import CatLib.FusionCategory.DominantRestriction

/-! # Applications of restriction of equivariance

The two categories have independent object and Hom universes.
-/

open CategoryTheory CatLib CatLib.EquivariantObject
open scoped CatLib.EquivariantObject.SubgroupAction
noncomputable section

universe u v w z y
variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [FusionCategory k C] [BraidedCategory C]
    {D : Type z} [Category.{y} D] [FusionCategory k D] [BraidedCategory D]
    {F : C ⥤ D} [F.Braided] [F.Additive] [F.Linear k] (dom : IsDominant F)
include dom

-- The same positive integer scales the dimension of every object
-- under any right adjoint, without a choice of lax monoidal structure.
example {R : D ⥤ C} (a : F ⊣ R) :
    ∃ n : ℕ, 0 < n ∧ ∀ Y : D, fusionFPDim k (R.obj Y) = n * fusionFPDim k Y := by
  obtain ⟨G,g,fin,H,B,cat,fus,act,ten,br,E,J,i,mi,h⟩ :=
    dom.exists_equivariant_restriction (k := k)
  refine ⟨H.index,Nat.pos_of_ne_zero H.index_ne_zero_of_finite,fun Y => ?_⟩
  rw [dom.fusionFPDim_rightAdjoint k a, h]

-- The factor through the weakly terminal quotient is an equivalence
-- precisely when the target has the least possible global dimension.
example :
    ∃ (B : Type (max u v)) (_ : Category.{v} B) (_ : BraidedFusionCategory k B)
      (Q : C ⥤ B) (_ : Q.Braided) (_ : Q.Additive) (_ : Q.Linear k),
      IsDominant Q ∧ fusionGlobalFPDim (C := B) k ≤ fusionGlobalFPDim (C := D) k ∧
      (fusionGlobalFPDim (C := D) k = fusionGlobalFPDim (C := B) k ↔
        ∃ E : LinearBraidedEquivalence k D B, MonoidallyIsomorphic (F ⋙ E.equiv.functor) Q) := by
  obtain ⟨B,cat,fus,Q,br,add,lin,dq,_,_,_,_,all⟩ :=
    exists_weakly_terminal_braided_quotient.{u,v,w,z,y} k C
  obtain ⟨T,bt,at',lt',dt,cmp,_⟩ := all F dom
  refine ⟨B,cat,fus,Q,br,add,lin,dq,globalFPDim_le_of_dominant k T dt,?_,?_⟩
  · intro eq
    let := (isEquivalence_iff_globalFPDim_of_dominant k T dt).mpr eq
    exact ⟨{ equiv := T.asEquivalence, braided := bt, additive := at', linear := lt' },cmp⟩
  · rintro ⟨E,_⟩
    exact fusionGlobalFPDim_equivalence k E.equiv

-- The quotient index detects equivalence before the first proper step.
example (h : fusionGlobalFPDim (C := C) k < 2 * fusionGlobalFPDim (C := D) k) :
    F.IsEquivalence := by
  obtain ⟨n,hn,_,all⟩ := exists_common_multiple_braided_indices.{u,v,w,z,y} k C
  obtain ⟨d,hd,dsize⟩ := all F dom
  have pos := lt_of_lt_of_le zero_lt_one (one_le_fusionGlobalFPDim k D)
  have lt : (d : ℝ) < 2 := dsize ▸ (div_lt_iff₀ pos).mpr h
  have lower := Nat.pos_of_dvd_of_pos hd hn
  have upper : d < 2 := by exact_mod_cast lt
  apply (isEquivalence_iff_globalFPDim_of_dominant k F dom).mpr
  exact (div_eq_one_iff_eq pos.ne').mp (by rw [dsize,show d = 1 by omega,Nat.cast_one])

-- Two composable dominant functors use the same action. Both
-- restriction squares paste to a comparison for the composite.
example {P : Type*} [Category* P] [FusionCategory k P] [BraidedCategory P]
    {T : D ⥤ P} [T.Braided] [T.Additive] [T.Linear k] (dt : IsDominant T) :
    ∃ (G : Type w) (_ : Group G) (_ : Fintype G) (H K : Subgroup G) (h : K ≤ H)
      (B : Type (max u v)) (_ : Category.{v} B) (_ : BraidedFusionCategory k B)
      (_ : CategoricalGroupAction G B) (_ : TensorGroupAction k G B)
      (_ : IsBraidedGroupAction G B)
      (E : LinearBraidedEquivalence k C (EquivariantObject G B))
      (J : LinearBraidedEquivalence k D (EquivariantObject H B))
      (L : LinearBraidedEquivalence k P (EquivariantObject K B)),
      MonoidallyIsomorphic (F ⋙ J.equiv.functor) (E.equiv.functor ⋙ restrict H B) ∧
      MonoidallyIsomorphic (T ⋙ L.equiv.functor) (J.equiv.functor ⋙ restrictLE h B) ∧
      MonoidallyIsomorphic ((F ⋙ T) ⋙ L.equiv.functor) (E.equiv.functor ⋙ restrict K B) := by
  let := BraidedFusionCategory.ofExisting k C
  obtain ⟨G,g,fin,B,cat,fus,act,ten,br,E,_,ker⟩ :=
    Deequivariantization.etale_quotient k C
  obtain ⟨H,J,i,mi,_,ker'⟩ := dom.restriction_in_stages E ker
  obtain ⟨K,h,L,j,_,_⟩ := dt.restriction_le_in_stages J ker'
  have p : MonoidallyIsomorphic (F ⋙ J.equiv.functor)
      (E.equiv.functor ⋙ restrict H B) := ⟨i,mi⟩
  refine ⟨G,g,fin,H,K,h,B,cat,fus,act,ten,br,E,J,L,p,j,?_⟩
  have r : MonoidallyIsomorphic (restrict K B) (restrict H B ⋙ restrictLE h B) :=
    ⟨restrictInStages h B,restrictInStages_monoidal h B⟩
  exact (MonoidallyIsomorphic.assoc F T L.equiv.functor).trans <|
    (j.whiskerLeft F).trans <|
    (MonoidallyIsomorphic.assoc F J.equiv.functor (restrictLE h B)).symm.trans <|
    (p.whiskerRight (restrictLE h B)).trans <|
    (MonoidallyIsomorphic.assoc E.equiv.functor (restrict H B) (restrictLE h B)).trans
      (r.symm.whiskerLeft E.equiv.functor)
