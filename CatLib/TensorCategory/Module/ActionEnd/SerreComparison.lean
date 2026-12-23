/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 01:15:18 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.SerreBimodule

/-! # Comparing two internal Serre isomorphisms -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd.Serre
open CategoryTheory MonoidalCategory MonoidalLeftAction Category ModuleInternalHom
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {k : Type*} [Field k] {C M : Type*} [Category* C] [Category* M]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k]
    {H : M → M → C} (h : ∀ m n, ModuleInternalHom C m n (H m n))
attribute [local instance] additiveRight
attribute [local instance 2000] RightRigidCategory.rightDual
variable {S T : M ⥤ M} (s : ∀ m n, (H m n)ᘁ ≅ H n (S.obj m))
    (t : ∀ m n, (H m n)ᘁ ≅ H n (T.obj m))

/-- The two ordinary naturality squares for (5.2), stated on its inverse. -/
structure NaturalDuality : Prop where
  post (m : M) {n l : M} (f : n ⟶ l) :
    precompose (h n _) (h l _) f ≫ (s m n).inv =
      (s m l).inv ≫ ((functor (h m)).map f)ᘁ
  pre {m n : M} (l : M) (f : m ⟶ n) :
    (functor (h l)).map (S.map f) ≫ (s n l).inv =
      (s m l).inv ≫ (precompose (h m l) (h n l) f)ᘁ

theorem scalar_eq {m n : M} (w : n ⟶ S.obj m) :
    serreDuality h s m n w = (λ_ (H m n)).inv ≫
      ((actingHomEquiv (h n _) (𝟙_ C)).symm ((λₗ[C] n).hom ≫ w) ≫ (s m n).inv) ▷
        H m n ≫ ε_ _ _ := by
  let g := (actingHomLinearEquiv k (h n _) (𝟙_ C)).symm (((λₗ[C] n).hom ≫ w) ≫ 𝟙 _)
  let d := tensorRightHomEquiv (𝟙_ C) (H m n) ((H m n)ᘁ) (𝟙_ C)
  change (((λ_ (H m n)).inv ≫ d.symm ((𝟙 _ ≫ g) ≫ (s m n).inv ≫ (λ_ _).inv)) ≫ 𝟙 _) = _
  unfold g
  rw [id_comp,comp_id,comp_id,transpose_linear,cancel_epi]
  apply d.injective
  erw [Equiv.apply_symm_apply,tensorRightHomEquiv_whiskerRight_comp_evaluation,assoc]

theorem slide_scalar {X Y : C} (a : 𝟙_ C ⟶ Yᘁ) (f : X ⟶ Y) :
    (λ_ X).inv ≫ (a ≫ fᘁ) ▷ X ≫ ε_ _ _ =
      f ≫ (λ_ Y).inv ≫ a ▷ Y ≫ ε_ _ _ := by
  rw [comp_whiskerRight,assoc _ _ (ε_ _ _),rightAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc,leftUnitor_inv_naturality_assoc]

variable (a : NaturalDuality h s)
include a

theorem scalar_post {m n l : M} (u : l ⟶ S.obj m) (f : n ⟶ l) :
    serreDuality h s m n (f ≫ u) = (functor (h m)).map f ≫ serreDuality h s m l u := by
  have e : (actingHomEquiv (h n _) (𝟙_ C)).symm ((λₗ[C] n).hom ≫ f ≫ u) =
      (actingHomEquiv (h l _) (𝟙_ C)).symm ((λₗ[C] l).hom ≫ u) ≫ precompose (h n _) (h l _) f := by
    apply (actingHomEquiv (h n _) (𝟙_ C)).injective
    rw [Equiv.apply_symm_apply,homEquiv_precompose,Equiv.apply_symm_apply]
    simp
  rw [scalar_eq,scalar_eq,e,assoc,a.post,← assoc _ (s m l).inv,slide_scalar]

theorem scalar_pre {m n l : M} (u : l ⟶ S.obj m) (f : m ⟶ n) :
    serreDuality h s n l (u ≫ S.map f) =
      precompose (h m l) (h n l) f ≫ serreDuality h s m l u := by
  have e : (actingHomEquiv (h l _) (𝟙_ C)).symm ((λₗ[C] l).hom ≫ u ≫ S.map f) =
      (actingHomEquiv (h l _) (𝟙_ C)).symm ((λₗ[C] l).hom ≫ u) ≫ (functor (h l)).map (S.map f) := by
    apply (actingHomEquiv (h l _) (𝟙_ C)).injective
    rw [Equiv.apply_symm_apply,homEquiv_postcompose,Equiv.apply_symm_apply,assoc]
  rw [scalar_eq,scalar_eq,e,assoc,a.pre,← assoc _ (s m l).inv,slide_scalar]

theorem NaturalDuality.pairing : SerreNaturality h s where
  post {m n l} u f X g := by
    change (actingHomLinearEquiv k (h m l) X).symm (g ≫ f) ≫ serreDuality h s m l u =
      (actingHomLinearEquiv k (h m n) X).symm g ≫ serreDuality h s m n (f ≫ u)
    rw [transpose_linear,transpose_linear,scalar_post h s a,← assoc]
    congr 1
    apply (actingHomEquiv (h m l) X).injective
    rw [Equiv.apply_symm_apply,homEquiv_postcompose,Equiv.apply_symm_apply]
  pre {m n l} u f X g := by
    change (actingHomLinearEquiv k (h n l) X).symm g ≫ serreDuality h s n l (u ≫ S.map f) =
      (actingHomLinearEquiv k (h m l) X).symm (X ⊴ₗ f ≫ g) ≫ serreDuality h s m l u
    rw [transpose_linear,transpose_linear,scalar_pre h s a,← assoc]
    congr 1
    apply (actingHomEquiv (h m l) X).injective
    rw [homEquiv_precompose,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

variable (b : NaturalDuality h t)
include b in
/-- The relative Serre functor is unique up to natural isomorphism using
only the naturality in Definition 5.5. -/
def naturalIso : S ≅ T := comparison h s t (a.pairing h s) (b.pairing h t)

include b in
/-- With the right squares, there is exactly one comparison intertwining
the given internal isomorphisms. It is automatically invertible. -/
theorem unique_internal (r : RightSquare h s) (q : RightSquare h t) :
    ∃! e : S ⟶ T, IsIso e ∧
      ∀ m n, (functor (h n)).map (e.app m) ≫ (t m n).inv = (s m n).inv := by
  exact ⟨(naturalIso h s t a b).hom,⟨inferInstance,
    comparison_internal h s t _ _ r q⟩,fun e he =>
      comparison_internal_unique h s t _ _ e he.2⟩

omit a in
theorem canonical_natural [FiniteAbelianCategory k M] (ex : IsExactModuleAction C M) :
    NaturalDuality h (duality h ex) where
  post := duality_post h ex
  pre := duality_pre h ex

end CatLib.ActionEnd.Serre
