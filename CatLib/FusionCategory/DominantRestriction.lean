/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:27:05 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.RightAdjoint
public import CatLib.FusionCategory.BraidedHomResize
public import CatLib.TensorCategory.Deequivariantization.EtaleQuotient
public import CatLib.TensorCategory.Equivariantization.Dominance
public import CatLib.TensorCategory.Equivariantization.RestrictionCriterion
public import CatLib.TensorCategory.Equivariantization.RestrictionTower

/-! # Dominant braided tensor functors are restrictions of equivariance

[Davydov–Müger–Nikshych–Ostrik, Corollary 3.24](https://arxiv.org/pdf/1009.2117v2#page=14).
One can choose the group, its action and the presentation of the source
before specifying the target or the functor. For each functor the index
of the resulting subgroup is the ratio of the global Frobenius–Perron
dimensions. A tower of such functors yields successive subgroups in
the original group. Forgetting the full group action gives a quotient
of greatest index that factors through each functor.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory EquivariantObject TensorFunctor
open scoped EquivariantObject.SubgroupAction FiniteGroupRepresentations Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

universe u v w z y

/-- For a dominant braided functor, a second functor trivializes the
transparent étale algebras in the middle category if their composite
does so in the source. Even a disconnected algebra can be tested.
The second functor preserves the epimorphic counit because it splits. -/
theorem IsDominant.trivializes_transparent_etale
    {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type*} [Category.{v} C] [Category.{v} D]
    [FusionCategory k C] [BraidedCategory C] [FusionCategory k D] [BraidedCategory D]
    {F : C ⥤ D} [F.Braided] [F.Additive] [F.Linear k] (dom : IsDominant F)
    {R : D ⥤ C} [R.LaxMonoidal] (a : F ⊣ R) [a.IsMonoidal]
    {B : Type*} [Category* B] [FusionCategory k B] (T : D ⥤ B)
    (ker : ∀ (A : C) [MonObj A], IsEtaleAlgebraObject A → (∀ X, Centralizes X A) →
      IsSumOfTensorUnits ((F ⋙ T).obj A))
    (A : D) [MonObj A] (et : IsEtaleAlgebraObject A) (tr : ∀ X, Centralizes X A) :
    IsSumOfTensorUnits (T.obj A) := by
  have q := ker (R.mapMon.obj (Mon.mk A)).X (et.rightAdjoint a)
    (fun X => centralizes_rightAdjoint a X A (tr _))
  let := FusionCategory.projective k A
  let := injective_of_projective A
  have := dom.epi_counit a A
  have : IsSplitEpi (a.counit.app A) := IsSplitEpi.mk'
    ⟨Projective.factorThru (𝟙 A) _, Projective.factorThru_comp _ _⟩
  exact q.quotient k (T.map (a.counit.app A))

section Stages
variable {k G : Type w} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    {C : Type u} [Category.{v} C] [FusionCategory k C] [BraidedCategory C]
    {D : Type z} [Category.{y} D] [FusionCategory k D] [BraidedCategory D]
    {F : C ⥤ D} [F.Braided] [F.Additive] [F.Linear k]
    {B : Type*} [Category* B] [FusionCategory k B] [BraidedCategory B]
    [CategoricalGroupAction G B] [TensorGroupAction k G B] [IsBraidedGroupAction G B]

/-- A restriction presentation can be extended along a dominant braided
tensor functor. The same triviality condition on transparent étale
algebras holds for the new presentation, so this step can be iterated
along a chain of functors without changing the base category. -/
theorem IsDominant.restriction_in_stages
    (dom : IsDominant F)
    (E : LinearBraidedEquivalence k C (EquivariantObject G B))
    (kernel : ∀ (A : C) [MonObj A], IsEtaleAlgebraObject A → (∀ X, Centralizes X A) →
      IsSumOfTensorUnits (E.equiv.functor.obj A).obj) :
    ∃ (H : Subgroup G) (J : LinearBraidedEquivalence k D (EquivariantObject H B))
      (i : F ⋙ J.equiv.functor ≅ E.equiv.functor ⋙ restrict H B),
      i.hom.IsMonoidal ∧
      fusionGlobalFPDim (C := C) k / fusionGlobalFPDim (C := D) k = H.index ∧
      ∀ (A : D) [MonObj A], IsEtaleAlgebraObject A → (∀ X, Centralizes X A) →
        IsSumOfTensorUnits (J.equiv.functor.obj A).obj := by
  let := TensorCategory.small_field k C
  obtain ⟨Q,catQ,fusQ,⟨N⟩⟩ := BraidedFusionCategory.exists_model_with_homs.{v} k D
  let T := F ⋙ N.equiv.functor
  have td : IsDominant T := dom.comp_equivalence_iso (G := N.equiv.functor) (Iso.refl _)
  let := SimpleClass.fintype k C
  obtain ⟨R,⟨a⟩⟩ := SemisimpleAdjoint.exists_rightAdjoint k T
  let := a.rightAdjointLaxMonoidal
  let A := R.mapMon.obj (Mon.trivial Q)
  have t := kernel A.X (induced_condensable (k := k) a).1 (induced_transparent a)
  obtain ⟨H,J,i,mi,_,h⟩ := td.restriction_of_isSum E a t
  rw [td.fusionFPDim_rightAdjoint k a, fusionFPDim_unit, mul_one] at h
  let j := (Functor.associator F N.equiv.functor J.equiv.functor).symm ≪≫ i
  have mj : j.hom.IsMonoidal := by
    simp only [j,Iso.trans_hom,Iso.symm_hom]
    infer_instance
  refine ⟨H,N.trans J,j,mj,by rw [fusionGlobalFPDim_equivalence k N.equiv, h],?_⟩
  intro A m et tr
  refine td.trivializes_transparent_etale a (J.equiv.functor ⋙ forget H B) ?_
    (N.equiv.functor.mapMon.obj (Mon.mk A)).X (et.map N.equiv.functor) ?_
  · intro X u q c
    exact (kernel X q c).iso ((forget H B).mapIso (i.app X).symm)
  · intro X
    exact ((tr (N.equiv.inverse.obj X)).map N.equiv.functor).of_iso_left
      (N.equiv.counitIso.app X)

/-- Form a subgroup inclusion inside the original group at each step of
a chain. The monoidal comparison uses restriction along this inclusion,
and the global dimension ratio is the relative subgroup index. -/
theorem IsDominant.restriction_le_in_stages
    (dom : IsDominant F)
    {H : Subgroup G} (E : LinearBraidedEquivalence k C (EquivariantObject H B))
    (kernel : ∀ (A : C) [MonObj A], IsEtaleAlgebraObject A → (∀ X, Centralizes X A) →
      IsSumOfTensorUnits (E.equiv.functor.obj A).obj) :
    ∃ (K : Subgroup G) (h : K ≤ H) (J : LinearBraidedEquivalence k D (EquivariantObject K B)),
      MonoidallyIsomorphic (F ⋙ J.equiv.functor) (E.equiv.functor ⋙ restrictLE h B) ∧
      fusionGlobalFPDim (C := C) k / fusionGlobalFPDim (C := D) k = K.relIndex H ∧
      ∀ (A : D) [MonObj A], IsEtaleAlgebraObject A → (∀ X, Centralizes X A) →
        IsSumOfTensorUnits (J.equiv.functor.obj A).obj := by
  obtain ⟨L,J,i,mi,ratio,ker⟩ := dom.restriction_in_stages E kernel
  obtain ⟨K,h,rfl⟩ : ∃ K : Subgroup G, K ≤ H ∧ K.subgroupOf H = L :=
    ⟨L.map H.subtype,Subgroup.map_subtype_le L,
      Subgroup.comap_map_eq_self_of_injective H.subtype_injective L⟩
  let e := braidedReindexSubgroup h B k
  refine ⟨K,h,J.trans e,?_,ratio,ker⟩
  have r : MonoidallyIsomorphic (F ⋙ J.equiv.functor)
      (E.equiv.functor ⋙ restrict (K.subgroupOf H) B) := ⟨i,mi⟩
  exact (MonoidallyIsomorphic.assoc F J.equiv.functor e.equiv.functor).symm.trans
    ((r.whiskerRight e.equiv.functor).trans
      (MonoidallyIsomorphic.assoc E.equiv.functor (restrict (K.subgroupOf H) B) _))

/-- For a fixed action trivializing the transparent étale algebras, the
forgetful quotient factors through every dominant braided functor. This
version keeps the quotient fixed across arbitrary target universes. -/
theorem IsDominant.factor_forget (dom : IsDominant F)
    (E : LinearBraidedEquivalence k C (EquivariantObject G B))
    (kernel : ∀ (A : C) [MonObj A], IsEtaleAlgebraObject A → (∀ X, Centralizes X A) →
      IsSumOfTensorUnits (E.equiv.functor.obj A).obj) :
    ∃ (T : D ⥤ B) (_ : T.Braided) (_ : T.Additive) (_ : T.Linear k),
      IsDominant T ∧ MonoidallyIsomorphic (F ⋙ T) (E.equiv.functor ⋙ forget G B) ∧
      ∃ d t : ℕ, d * t = Nat.card G ∧
        fusionGlobalFPDim (C := C) k / fusionGlobalFPDim (C := D) k = d ∧
        fusionGlobalFPDim (C := D) k / fusionGlobalFPDim (C := B) k = t := by
  have pb := lt_of_lt_of_le zero_lt_one (one_le_fusionGlobalFPDim k B)
  obtain ⟨H,J,i,mi,ratio,_⟩ := dom.restriction_in_stages E kernel
  refine ⟨J.equiv.functor ⋙ forget H B,inferInstance,inferInstance,inferInstance,
    dominant_forget J.equiv,?_,H.index,Nat.card H,H.index_mul_card,ratio,?_⟩
  · have h : MonoidallyIsomorphic (F ⋙ J.equiv.functor)
        (E.equiv.functor ⋙ restrict H B) := ⟨i,mi⟩
    have r : MonoidallyIsomorphic (restrict H B ⋙ forget H B) (forget G B) :=
      ⟨restrictForget H B,restrictForget_monoidal H B⟩
    exact (MonoidallyIsomorphic.assoc F J.equiv.functor (forget H B)).symm.trans
      ((h.whiskerRight (forget H B)).trans
        ((MonoidallyIsomorphic.assoc E.equiv.functor (restrict H B) (forget H B)).trans
          (r.whiskerLeft E.equiv.functor)))
  · rw [fusionGlobalFPDim_equivalence k J.equiv,EquivariantObject.globalFPDim,
      mul_div_cancel_right₀ _ pb.ne',Nat.card_eq_fintype_card]

end Stages

/-- A single presentation of the source works for every dominant linear
braided tensor functor out of it. The chosen group and action depend
only on the source. The subgroup and the target comparison can vary. -/
theorem exists_restriction_model (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [FusionCategory k C] [BraidedCategory C] :
    ∃ (G : Type w) (_ : Group G) (_ : Fintype G)
      (B : Type (max u v)) (_ : Category.{v} B) (_ : BraidedFusionCategory k B)
      (_ : CategoricalGroupAction G B) (_ : TensorGroupAction k G B)
      (_ : IsBraidedGroupAction G B)
      (E : LinearBraidedEquivalence k C (EquivariantObject G B)),
      fusionGlobalFPDim (C := B) k = fusionGlobalFPDim (C := C) k / Nat.card G ∧
      ∀ {D : Type z} [Category.{y} D] [FusionCategory k D] [BraidedCategory D]
        (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k], IsDominant F →
        ∃ (H : Subgroup G) (J : LinearBraidedEquivalence k D (EquivariantObject H B))
          (i : F ⋙ J.equiv.functor ≅ E.equiv.functor ⋙ restrict H B),
          i.hom.IsMonoidal ∧
          fusionGlobalFPDim (C := C) k / fusionGlobalFPDim (C := D) k = H.index := by
  let := BraidedFusionCategory.ofExisting k C
  obtain ⟨G,g,fin,B,cat,fus,act,ten,br,E,size,kernel⟩ :=
    Deequivariantization.etale_quotient k C
  refine ⟨G,g,fin,B,cat,fus,act,ten,br,E,size,?_⟩
  intro D d f b F braided add lin dom
  obtain ⟨H,J,i,mi,h,_⟩ := dom.restriction_in_stages E kernel
  exact ⟨H,J,i,mi,h⟩


/-- DMNO, Corollary 3.24. The square comparing a dominant braided tensor
functor with restriction commutes up to a monoidal natural isomorphism. -/
theorem IsDominant.exists_equivariant_restriction {k : Type w} [Field k] [IsAlgClosed k]
    [CharZero k] {C : Type u} [Category.{v} C] [FusionCategory k C] [BraidedCategory C]
    {D : Type z} [Category.{y} D] [FusionCategory k D] [BraidedCategory D]
    {F : C ⥤ D} [F.Braided] [F.Additive] [F.Linear k] (dom : IsDominant F) :
    ∃ (G : Type w) (_ : Group G) (_ : Fintype G) (H : Subgroup G)
      (B : Type (max u v)) (_ : Category.{v} B) (_ : BraidedFusionCategory k B)
      (_ : CategoricalGroupAction G B) (_ : TensorGroupAction k G B)
      (_ : IsBraidedGroupAction G B)
      (E : LinearBraidedEquivalence k C (EquivariantObject G B))
      (J : LinearBraidedEquivalence k D (EquivariantObject H B))
      (i : F ⋙ J.equiv.functor ≅ E.equiv.functor ⋙ restrict H B),
      i.hom.IsMonoidal ∧
      fusionGlobalFPDim (C := C) k / fusionGlobalFPDim (C := D) k = H.index := by
  obtain ⟨G,g,fin,B,cat,fus,act,ten,br,E,_,all⟩ := exists_restriction_model.{u,v,w,z,y} k C
  obtain ⟨H,J,i,mi,h⟩ := all F dom
  exact ⟨G,g,fin,H,B,cat,fus,act,ten,br,E,J,i,mi,h⟩

/-- A weakly terminal braided quotient, with the largest index. It
factors through every dominant braided functor up to monoidal natural
isomorphism. The factor is itself dominant and braided. The two indices
multiply to the index of the quotient. No uniqueness of factors is
asserted. -/
theorem exists_weakly_terminal_braided_quotient (k : Type w) [Field k] [IsAlgClosed k]
    [CharZero k] (C : Type u) [Category.{v} C] [FusionCategory k C] [BraidedCategory C] :
    ∃ (B : Type (max u v)) (_ : Category.{v} B) (_ : BraidedFusionCategory k B)
      (Q : C ⥤ B) (_ : Q.Braided) (_ : Q.Additive) (_ : Q.Linear k),
      IsDominant Q ∧ ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ fusionGlobalFPDim (C := C) k ∧
      fusionGlobalFPDim (C := C) k / fusionGlobalFPDim (C := B) k = n ∧
      ∀ {D : Type z} [Category.{y} D] [FusionCategory k D] [BraidedCategory D]
        (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k], IsDominant F →
        ∃ (T : D ⥤ B) (_ : T.Braided) (_ : T.Additive) (_ : T.Linear k),
          IsDominant T ∧ MonoidallyIsomorphic (F ⋙ T) Q ∧
          ∃ d t : ℕ, d * t = n ∧
            fusionGlobalFPDim (C := C) k / fusionGlobalFPDim (C := D) k = d ∧
            fusionGlobalFPDim (C := D) k / fusionGlobalFPDim (C := B) k = t := by
  let := BraidedFusionCategory.ofExisting k C
  obtain ⟨G,g,fin,B,cat,fus,act,ten,br,E,size,kernel⟩ :=
    Deequivariantization.etale_quotient k C
  have pos : 0 < (Nat.card G : ℝ) := by exact_mod_cast Nat.card_pos (α := G)
  have pb := lt_of_lt_of_le zero_lt_one (one_le_fusionGlobalFPDim k B)
  have bnd := one_le_fusionGlobalFPDim k B
  rw [size, le_div_iff₀ pos, one_mul] at bnd
  refine ⟨B,cat,fus,E.equiv.functor ⋙ forget G B,inferInstance,inferInstance,inferInstance,
    dominant_forget E.equiv,Nat.card G,Nat.card_pos,bnd,?_,?_⟩
  · exact (div_eq_iff pb.ne').mpr (by rw [mul_comm,size,div_mul_cancel₀ _ pos.ne'])
  intro D dst f b F braided add lin dom
  exact dom.factor_forget E kernel

/-- A uniform arithmetic consequence. For a fixed source the indices of
all dominant braided tensor functors divide a single positive integer
bounded by the global dimension of the source. -/
theorem exists_common_multiple_braided_indices (k : Type w) [Field k] [IsAlgClosed k]
    [CharZero k] (C : Type u) [Category.{v} C] [FusionCategory k C] [BraidedCategory C] :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ fusionGlobalFPDim (C := C) k ∧
      ∀ {D : Type z} [Category.{y} D] [FusionCategory k D] [BraidedCategory D]
        (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k], IsDominant F →
        ∃ d : ℕ, d ∣ n ∧ fusionGlobalFPDim (C := C) k / fusionGlobalFPDim (C := D) k = d := by
  obtain ⟨B,cat,fus,Q,br,add,lin,_,n,pos,bnd,_,all⟩ :=
    exists_weakly_terminal_braided_quotient.{u,v,w,z,y} k C
  refine ⟨n,pos,bnd,?_⟩
  intro D d f b F braided add' lin' dom
  obtain ⟨T,_,_,_,_,_,m,t,eq,size,_⟩ := all F dom
  exact ⟨m,⟨t,eq.symm⟩,size⟩

end CatLib
