/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/SingularHomology/CellComplement/Basic, Lemmas/SingularHomology/CellComplement.
-/
module

public import CatLib.AlgebraicTopology.SingularHomology.MayerVietoris
public import CatLib.AlgebraicTopology.SingularHomology.ChainModule

@[expose] public section

/-!
# Subspaces and unions in the Mayer–Vietoris sequence
-/
section

universe w v u t

open CategoryTheory Limits AlgebraicTopology Simplicial Opposite

namespace SingularHomology

section Ambient

variable {S : Type w} [TopologicalSpace S]

/-- A subset `W'` of a subspace `T` which consists of the points of `T` lying in a subset `W` of
`T` is, as a space, the subspace `W` of the ambient space. -/
def subspaceHomeomorph {T W : Set S} (W' : Set ↥T) (hWT : W ⊆ T)
    (h : ∀ x : ↥T, x ∈ W' ↔ (x : S) ∈ W) : ↥W' ≃ₜ ↥W where
  toFun x := ⟨x.1.1, (h x.1).1 x.2⟩
  invFun a := ⟨⟨a.1, hWT a.2⟩, (h _).2 a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

end Ambient

section Union

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
variable {S : Type w} [TopologicalSpace S] (A B : Set S)

/-- Two open sets cover their union by open subsets of the union. -/
theorem interior_preimage_union_eq_univ (hA : IsOpen A) (hB : IsOpen B) :
    interior (Subtype.val ⁻¹' A : Set ↥(A ∪ B)) ∪ interior (Subtype.val ⁻¹' B : Set ↥(A ∪ B))
      = Set.univ := by
  rw [(hA.preimage continuous_subtype_val).interior_eq,
    (hB.preimage continuous_subtype_val).interior_eq, Set.eq_univ_iff_forall]
  exact fun x => x.2

/-- The intersection of two sets, seen inside their union, is their intersection. -/
def unionInterIso :
    TopCat.of ↥((Subtype.val ⁻¹' A : Set ↥(A ∪ B)) ∩ Subtype.val ⁻¹' B) ≅ TopCat.of ↥(A ∩ B) :=
  TopCat.isoOfHomeo (subspaceHomeomorph _
    (Set.inter_subset_left.trans Set.subset_union_left) fun _ => Iff.rfl)

end Union

end SingularHomology
end

section

universe w v u t

open CategoryTheory Limits AlgebraicTopology Simplicial Opposite

namespace SingularHomology

section Ambient

variable {S : Type w} [TopologicalSpace S]

/-- Inclusions of subspaces compose. -/
theorem subspaceInclusion_comp {U V W : Set S} (h₁ : U ⊆ V) (h₂ : V ⊆ W) :
    subspaceInclusion h₁ ≫ subspaceInclusion h₂ = subspaceInclusion (h₁.trans h₂) :=
  rfl

end Ambient

section Union

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
variable {S : Type w} [TopologicalSpace S] (A B : Set S)

/-- The first of two sets, seen inside their union, is the first set. -/
def unionLeftIso : TopCat.of ↥(Subtype.val ⁻¹' A : Set ↥(A ∪ B)) ≅ TopCat.of ↥A :=
  TopCat.isoOfHomeo (subspaceHomeomorph _ Set.subset_union_left fun _ => Iff.rfl)

/-- The second of two sets, seen inside their union, is the second set. -/
def unionRightIso : TopCat.of ↥(Subtype.val ⁻¹' B : Set ↥(A ∪ B)) ≅ TopCat.of ↥B :=
  TopCat.isoOfHomeo (subspaceHomeomorph _ Set.subset_union_right fun _ => Iff.rfl)

/-- The connecting morphism of the Mayer-Vietoris sequence of two open subsets `A`, `B` of a
space: from the homology of `A ∪ B` in degree `n + 1` to the homology of `A ∩ B` in degree
`n`. -/
noncomputable def unionMayerVietorisδ (hA : IsOpen A) (hB : IsOpen B) (n : ℕ) :
    ((singularHomologyFunctor C (n + 1)).obj R).obj (TopCat.of ↥(A ∪ B)) ⟶
      ((singularHomologyFunctor C n).obj R).obj (TopCat.of ↥(A ∩ B)) :=
  mayerVietorisδ R (Subtype.val ⁻¹' A : Set ↥(A ∪ B)) (Subtype.val ⁻¹' B)
      (interior_preimage_union_eq_univ A B hA hB) n ≫
    ((singularHomologyFunctor C n).obj R).map (unionInterIso A B).hom

/-- The connecting morphism followed by the maps induced by the inclusions of `A ∩ B` into `A`
and `B` is zero. -/
theorem unionMayerVietorisδ_comp_lift (hA : IsOpen A) (hB : IsOpen B) (n : ℕ) :
    unionMayerVietorisδ R A B hA hB n ≫ biprod.lift
        (((singularHomologyFunctor C n).obj R).map
          (subspaceInclusion (Set.inter_subset_left : A ∩ B ⊆ A)))
        (((singularHomologyFunctor C n).obj R).map
          (subspaceInclusion (Set.inter_subset_right : A ∩ B ⊆ B))) = 0 := by
  have h := mayerVietorisδ_comp_lift R (Subtype.val ⁻¹' A : Set ↥(A ∪ B)) (Subtype.val ⁻¹' B)
    (interior_preimage_union_eq_univ A B hA hB) n
  have h₁ := congrArg (fun φ => φ ≫ biprod.fst) h
  have h₂ := congrArg (fun φ => φ ≫ biprod.snd) h
  simp only [Category.assoc, biprod.lift_fst, biprod.lift_snd, zero_comp] at h₁ h₂
  rw [unionMayerVietorisδ, Category.assoc]
  ext
  · rw [Category.assoc, Category.assoc, biprod.lift_fst, zero_comp, ← Functor.map_comp]
    have e : (unionInterIso A B).hom ≫ subspaceInclusion (Set.inter_subset_left : A ∩ B ⊆ A)
        = subspaceInclusion Set.inter_subset_left ≫ (unionLeftIso A B).hom := rfl
    rw [e, Functor.map_comp, reassoc_of% h₁, zero_comp]
  · rw [Category.assoc, Category.assoc, biprod.lift_snd, zero_comp, ← Functor.map_comp]
    have e : (unionInterIso A B).hom ≫ subspaceInclusion (Set.inter_subset_right : A ∩ B ⊆ B)
        = subspaceInclusion Set.inter_subset_right ≫ (unionRightIso A B).hom := rfl
    rw [e, Functor.map_comp, reassoc_of% h₂, zero_comp]

/-- The difference of the maps induced by the inclusions of `A` and `B` into `A ∪ B`, followed
by the connecting morphism, is zero. -/
theorem desc_comp_unionMayerVietorisδ (hA : IsOpen A) (hB : IsOpen B) (n : ℕ) :
    biprod.desc
        (((singularHomologyFunctor C (n + 1)).obj R).map
          (subspaceInclusion (Set.subset_union_left : A ⊆ A ∪ B)))
        (-((singularHomologyFunctor C (n + 1)).obj R).map
          (subspaceInclusion (Set.subset_union_right : B ⊆ A ∪ B)))
      ≫ unionMayerVietorisδ R A B hA hB n = 0 := by
  have h := desc_subspaceι_comp_mayerVietorisδ R (Subtype.val ⁻¹' A : Set ↥(A ∪ B))
    (Subtype.val ⁻¹' B) (interior_preimage_union_eq_univ A B hA hB) n
  have h₁ := congrArg (fun φ => biprod.inl ≫ φ) h
  have h₂ := congrArg (fun φ => biprod.inr ≫ φ) h
  simp only [biprod.inl_desc_assoc, biprod.inr_desc_assoc, comp_zero, Preadditive.neg_comp,
    neg_eq_zero] at h₁ h₂
  have eA : subspaceInclusion (Set.subset_union_left : A ⊆ A ∪ B)
      = (unionLeftIso A B).inv ≫ subspaceι (Subtype.val ⁻¹' A : Set ↥(A ∪ B)) := rfl
  have eB : subspaceInclusion (Set.subset_union_right : B ⊆ A ∪ B)
      = (unionRightIso A B).inv ≫ subspaceι (Subtype.val ⁻¹' B : Set ↥(A ∪ B)) := rfl
  rw [unionMayerVietorisδ]
  ext
  · rw [biprod.inl_desc_assoc, comp_zero, eA, Functor.map_comp, Category.assoc,
      reassoc_of% h₁, zero_comp, comp_zero]
  · rw [biprod.inr_desc_assoc, comp_zero, eB, Functor.map_comp, Preadditive.neg_comp,
      Category.assoc, reassoc_of% h₂, zero_comp, comp_zero, neg_zero]

/-- **Mayer-Vietoris sequence of two open subsets**, exactness at the homology of the
intersection: `H_(n+1)(A ∪ B) ⟶ H_n(A ∩ B) ⟶ H_n(A) ⊞ H_n(B)` is exact. -/
theorem unionMayerVietoris_exact₁ (hA : IsOpen A) (hB : IsOpen B) (n : ℕ) :
    (ShortComplex.mk _ _ (unionMayerVietorisδ_comp_lift R A B hA hB n)).Exact := by
  refine ShortComplex.exact_of_iso ?_ (mayerVietoris_exact₁ R (Subtype.val ⁻¹' A : Set ↥(A ∪ B))
    (Subtype.val ⁻¹' B) (interior_preimage_union_eq_univ A B hA hB) n)
  refine ShortComplex.isoMk (Iso.refl _)
    (((singularHomologyFunctor C n).obj R).mapIso (unionInterIso A B))
    (biprod.mapIso (((singularHomologyFunctor C n).obj R).mapIso (unionLeftIso A B))
      (((singularHomologyFunctor C n).obj R).mapIso (unionRightIso A B))) ?_ ?_
  · exact (Category.id_comp _).trans rfl
  · show ((singularHomologyFunctor C n).obj R).map (unionInterIso A B).hom ≫ biprod.lift _ _
      = biprod.lift _ _ ≫ biprod.map (((singularHomologyFunctor C n).obj R).map
          (unionLeftIso A B).hom) (((singularHomologyFunctor C n).obj R).map
          (unionRightIso A B).hom)
    ext
    · rw [Category.assoc, Category.assoc, biprod.lift_fst, biprod.map_fst, biprod.lift_fst_assoc,
        ← Functor.map_comp, ← Functor.map_comp]
      rfl
    · rw [Category.assoc, Category.assoc, biprod.lift_snd, biprod.map_snd, biprod.lift_snd_assoc,
        ← Functor.map_comp, ← Functor.map_comp]
      rfl

/-- **Mayer-Vietoris sequence of two open subsets**, exactness at the homology of the union:
`H_(n+1)(A) ⊞ H_(n+1)(B) ⟶ H_(n+1)(A ∪ B) ⟶ H_n(A ∩ B)` is exact. -/
theorem unionMayerVietoris_exact₃ (hA : IsOpen A) (hB : IsOpen B) (n : ℕ) :
    (ShortComplex.mk _ _ (desc_comp_unionMayerVietorisδ R A B hA hB n)).Exact := by
  refine ShortComplex.exact_of_iso ?_ (mayerVietoris_exact₃ R (Subtype.val ⁻¹' A : Set ↥(A ∪ B))
    (Subtype.val ⁻¹' B) (interior_preimage_union_eq_univ A B hA hB) n)
  refine ShortComplex.isoMk
    (biprod.mapIso (((singularHomologyFunctor C (n + 1)).obj R).mapIso (unionLeftIso A B))
      (((singularHomologyFunctor C (n + 1)).obj R).mapIso (unionRightIso A B)))
    (Iso.refl _) (((singularHomologyFunctor C n).obj R).mapIso (unionInterIso A B)) ?_ ?_
  · show biprod.map (((singularHomologyFunctor C (n + 1)).obj R).map (unionLeftIso A B).hom)
        (((singularHomologyFunctor C (n + 1)).obj R).map (unionRightIso A B).hom)
          ≫ biprod.desc _ _ = biprod.desc _ _ ≫ 𝟙 _
    rw [Category.comp_id]
    ext
    · rw [biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc, ← Functor.map_comp]
      rfl
    · rw [biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc, Preadditive.comp_neg,
        ← Functor.map_comp]
      rfl
  · exact (Category.id_comp _).trans rfl

/-- The connecting morphism `H_(n+1)(A ∪ B) ⟶ H_n(A ∩ B)` is a monomorphism when `A` and `B`
have no homology in degree `n + 1`. -/
theorem mono_unionMayerVietorisδ (hA : IsOpen A) (hB : IsOpen B) (n : ℕ)
    (hA' : IsZero (((singularHomologyFunctor C (n + 1)).obj R).obj (TopCat.of ↥A)))
    (hB' : IsZero (((singularHomologyFunctor C (n + 1)).obj R).obj (TopCat.of ↥B))) :
    Mono (unionMayerVietorisδ R A B hA hB n) :=
  (unionMayerVietoris_exact₃ R A B hA hB n).mono_g
    (((biprod_isZero_iff _ _).2 ⟨hA', hB'⟩).eq_of_src _ _)

/-- The connecting morphism `H_(n+1)(A ∪ B) ⟶ H_n(A ∩ B)` is an epimorphism when `A` and `B`
have no homology in degree `n`. -/
theorem epi_unionMayerVietorisδ (hA : IsOpen A) (hB : IsOpen B) (n : ℕ)
    (hA' : IsZero (((singularHomologyFunctor C n).obj R).obj (TopCat.of ↥A)))
    (hB' : IsZero (((singularHomologyFunctor C n).obj R).obj (TopCat.of ↥B))) :
    Epi (unionMayerVietorisδ R A B hA hB n) :=
  (unionMayerVietoris_exact₁ R A B hA hB n).epi_f
    (((biprod_isZero_iff _ _).2 ⟨hA', hB'⟩).eq_of_tgt _ _)

/-- If `A ∪ B` has no homology in degree `n + 1`, a class of `A ∩ B` in degree `n` is determined
by its images in `A` and in `B`. -/
theorem mono_lift_map_subspaceInclusion (hA : IsOpen A) (hB : IsOpen B) (n : ℕ)
    (h : IsZero (((singularHomologyFunctor C (n + 1)).obj R).obj (TopCat.of ↥(A ∪ B)))) :
    Mono (biprod.lift
      (((singularHomologyFunctor C n).obj R).map
        (subspaceInclusion (Set.inter_subset_left : A ∩ B ⊆ A)))
      (((singularHomologyFunctor C n).obj R).map
        (subspaceInclusion (Set.inter_subset_right : A ∩ B ⊆ B)))) :=
  (unionMayerVietoris_exact₁ R A B hA hB n).mono_g (h.eq_of_src _ _)

/-- The connecting morphism `H_1(A ∪ B) ⟶ H_0(A ∩ B)` followed by the augmentation of `A ∩ B`
is zero. -/
theorem unionMayerVietorisδ_comp_singularHomology₀ε (hA : IsOpen A) (hB : IsOpen B) :
    unionMayerVietorisδ R A B hA hB 0 ≫ (TopCat.of ↥(A ∩ B)).singularHomology₀ε R = 0 := by
  have h := congrArg (fun φ => φ ≫ biprod.fst) (unionMayerVietorisδ_comp_lift R A B hA hB 0)
  simp only [Category.assoc, biprod.lift_fst, zero_comp] at h
  rw [← singularHomologyFunctor_map_singularHomology₀ε
    (subspaceInclusion (Set.inter_subset_left : A ∩ B ⊆ A)) R, reassoc_of% h, zero_comp]

/-- For path-connected open sets `A` and `B`, the sequence `H_1(A ∪ B) ⟶ H_0(A ∩ B) ⟶ R` formed
by the connecting morphism and the augmentation is exact. -/
theorem unionMayerVietoris_exact_singularHomology₀ε (hA : IsOpen A) (hB : IsOpen B)
    [PathConnectedSpace A] [PathConnectedSpace B] :
    (ShortComplex.mk _ _ (unionMayerVietorisδ_comp_singularHomology₀ε R A B hA hB)).Exact := by
  have hm : Mono (biprod.lift (inv ((TopCat.of A).singularHomology₀ε R))
      (inv ((TopCat.of B).singularHomology₀ε R))) :=
    mono_of_mono_fac (biprod.lift_fst _ _)
  have hl : biprod.lift
        (((singularHomologyFunctor C 0).obj R).map
          (subspaceInclusion (Set.inter_subset_left : A ∩ B ⊆ A)))
        (((singularHomologyFunctor C 0).obj R).map
          (subspaceInclusion (Set.inter_subset_right : A ∩ B ⊆ B)))
      = (TopCat.of ↥(A ∩ B)).singularHomology₀ε R
        ≫ biprod.lift (inv ((TopCat.of A).singularHomology₀ε R))
          (inv ((TopCat.of B).singularHomology₀ε R)) := by
    ext
    · rw [biprod.lift_fst, Category.assoc, biprod.lift_fst, IsIso.eq_comp_inv]
      exact singularHomologyFunctor_map_singularHomology₀ε _ R
    · rw [biprod.lift_snd, Category.assoc, biprod.lift_snd, IsIso.eq_comp_inv]
      exact singularHomologyFunctor_map_singularHomology₀ε _ R
  let φ : ShortComplex.mk _ _ (unionMayerVietorisδ_comp_singularHomology₀ε R A B hA hB)
      ⟶ ShortComplex.mk _ _ (unionMayerVietorisδ_comp_lift R A B hA hB 0) :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := biprod.lift (inv ((TopCat.of A).singularHomology₀ε R))
        (inv ((TopCat.of B).singularHomology₀ε R))
      comm₁₂ := (Category.id_comp _).trans (Category.comp_id _).symm
      comm₂₃ := (Category.id_comp _).trans hl }
  have h1 : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 _))
  have h2 : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have h3 : Mono φ.τ₃ := hm
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2
    (unionMayerVietoris_exact₁ R A B hA hB 0)

end Union
end SingularHomology
end
