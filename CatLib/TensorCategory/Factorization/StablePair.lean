/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 23:36:12 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.PairMinimum

/-! # Projective covers stable under both translations -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
open scoped Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace FiniteFactorization

universe l v
variable (k : Type l) [Field k] [IsAlgClosed k] {A B C : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    (j : C ⥤ B) [j.Additive] [j.Monoidal] [IsTensorFunctor k j]

theorem stable_pair_cover (Z : B) :
    ∃ (P : A) (Q : C) (T : B) (q : T ⟶ (i.obj P ⊗ Z) ⊗ j.obj Q),
      0 < fpDim k P ∧ 0 < fpDim k Q ∧ IsProjectiveCover q ∧
      ∀ (X : A) (Y : C),
        IsProjectiveCover ((tensorLeft (i.obj X) ⋙ tensorRight (j.obj Y)).map q) := by
  obtain ⟨P,Q,T,q,hP,hQ,p,qpos,hq,least⟩ := pair_minimum k i j Z
  refine ⟨P,Q,T,q,p,qpos,hq,?_⟩
  intro X Y
  have := hq.epi
  have := hq.projective
  have := projective_tensor_left (i.obj X) T
  have := projective_tensor_right (i.obj X ⊗ T) (j.obj Y)
  let L := tensorLeft (i.obj X) ⋙ tensorRight (j.obj Y)
  have : Projective (L.obj T) := inferInstanceAs (Projective ((i.obj X ⊗ T) ⊗ j.obj Y))
  have : Epi (L.map q) := by
    have := MultiringCategory.epi_tensorHom k (𝟙 (i.obj X)) q
    change Epi ((i.obj X ◁ q) ▷ j.obj Y)
    simpa only [id_tensorHom,tensorHom_id] using
      MultiringCategory.epi_tensorHom k (𝟙 (i.obj X) ⊗ₘ q) (𝟙 (j.obj Y))
  have := projective_tensor_left X P
  have := projective_tensor_right Q Y
  let e : L.obj ((i.obj P ⊗ Z) ⊗ j.obj Q) ≅ (i.obj (X ⊗ P) ⊗ Z) ⊗ j.obj (Q ⊗ Y) :=
    tensorIso ((α_ _ _ _).symm ≪≫ tensorIso (α_ _ _ _).symm (Iso.refl _)) (Iso.refl _) ≪≫
      α_ _ _ _ ≪≫ tensorIso (tensorIso (Functor.Monoidal.μIso i X P) (Iso.refl Z))
        (Functor.Monoidal.μIso j Q Y)
  apply isProjectiveCover_of_fpDim_le k (𝟭 B) (L.map q)
  intro S s hS es
  refine le_trans ?_ (least (X ⊗ P) (Q ⊗ Y) (s ≫ e.hom))
  change fpDim k ((i.obj X ⊗ T) ⊗ j.obj Y) ≤ _
  rw [fpDim_tensor,fpDim_tensor,(IsTensorFunctor.toQuasiTensorStructure k i).finiteFPDim_map k,
    (IsTensorFunctor.toQuasiTensorStructure k j).finiteFPDim_map k,fpDim_tensor,fpDim_tensor]
  exact le_of_eq (by field_simp [p.ne',qpos.ne'])


omit [IsAlgClosed k] [i.Additive] [IsTensorFunctor k i] [j.Additive] [IsTensorFunctor k j] in
/-- A cover stable on both sides detects every map to a product.
Transpose to a map into the simple unit and use the translated cover. -/
theorem stable_pair_factor {T Z : B} (q : T ⟶ Z)
    (stable : ∀ (X : A) (Y : C),
      IsProjectiveCover ((tensorLeft (i.obj X) ⋙ tensorRight (j.obj Y)).map q))
    (U : A) (V : C) (f : T ⟶ i.obj U ⊗ j.obj V) :
    ∃ g, q ≫ g = f := by
  let := mapExactPairing i U (Uᘁ)
  let := mapExactPairing j (ᘁV) V
  let adj := (tensorLeftAdjunction (i.obj U) (i.obj (Uᘁ))).comp
    (tensorRightAdjunction (j.obj (ᘁV)) (j.obj V))
  let e := tensorIso (Iso.refl (i.obj U)) (λ_ (j.obj V))
  obtain ⟨b,hb⟩ := (adj.homEquiv T (𝟙_ B)).surjective (f ≫ e.inv)
  have := RingCategory.simpleUnit (C := B) k
  obtain ⟨a,rfl⟩ := (stable (Uᘁ) (ᘁV)).factors_to_simple k b
  rw [adj.homEquiv_naturality_left] at hb
  exact ⟨adj.homEquiv Z (𝟙_ B) a ≫ e.hom,by rw [← Category.assoc,hb,Category.assoc,Iso.inv_hom_id,Category.comp_id]⟩


omit [IsAlgClosed k] [i.Additive] [IsTensorFunctor k i] [j.Additive] [IsTensorFunctor k j] in
def pair_translate (P X : A) (Y Q : C) :
    i.obj (P ⊗ X) ⊗ j.obj (Y ⊗ Q) ≅
      (i.obj P ⊗ (i.obj X ⊗ j.obj Y)) ⊗ j.obj Q :=
  tensorIso (Functor.Monoidal.μIso i P X).symm (Functor.Monoidal.μIso j Y Q).symm ≪≫
    (α_ _ _ _).symm ≪≫ tensorIso (α_ _ _ _) (Iso.refl _)

/-- Any subobject of a product splits off after a nonzero translation
on each side. There is no hypothesis on the intersection. -/
theorem split_after_translation {W : B} {X : A} {Y : C} (m : W ⟶ i.obj X ⊗ j.obj Y)
    [Mono m] : ∃ (P : A) (Q : C), 0 < fpDim k P ∧ 0 < fpDim k Q ∧
      ∃ r : i.obj (P ⊗ X) ⊗ j.obj (Y ⊗ Q) ⟶ (i.obj P ⊗ W) ⊗ j.obj Q, Epi r := by
  obtain ⟨P,Q,T,q,p,qpos,hq,stable⟩ := stable_pair_cover k i j (cokernel m)
  let S := ShortComplex.mk m (cokernel.π m) (cokernel.condition m)
  have ex : S.ShortExact := { exact := ShortComplex.exact_cokernel _ }
  let L := tensorLeft (i.obj P) ⋙ tensorRight (j.obj Q)
  have t : (S.map L).ShortExact := MultiringCategory.exact_right (k := k) _ _
    (MultiringCategory.exact_left (k := k) _ _ ex)
  have := t.epi_g
  have := hq.projective
  have := hq.epi
  let e := pair_translate k i j P X Y Q
  let b := Projective.factorThru q (S.map L).g
  obtain ⟨f,hf⟩ := stable_pair_factor k i j q stable (P ⊗ X) (Y ⊗ Q) (b ≫ e.inv)
  have fs : (f ≫ e.hom) ≫ (S.map L).g = 𝟙 _ := by
    apply (cancel_epi q).mp
    rw [← Category.assoc,← Category.assoc,hf,Category.assoc,Category.assoc,
      Iso.inv_hom_id_assoc,Category.comp_id]
    exact Projective.factorThru_comp q (S.map L).g
  let d := ShortComplex.Splitting.ofExactOfSection _ t.exact _ fs t.mono_f
  have := epi_of_epi_fac d.f_r
  exact ⟨P,Q,p,qpos,e.hom ≫ d.r,by infer_instance⟩

end FiniteFactorization
end CatLib
