/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:52:09 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Finite
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Preadditive.LeftExact

/-! # Group gradings by natural orthogonal projectors -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
open scoped ZeroObject
set_option backward.isDefEq.respectTransparency false

/-- The projector description permits infinite grading groups. The
multiplication axiom is stated on the images of the projections. -/
structure TensorGrading (G C : Type*) [Group G] [Category* C] [Abelian C] [MonoidalCategory C] where
  π (g : G) : 𝟭 C ⟶ 𝟭 C
  idem (g : G) (X : C) : (π g).app X ≫ (π g).app X = (π g).app X
  orthogonal {g h : G} (p : g ≠ h) (X : C) : (π g).app X ≫ (π h).app X = 0
  total (X : C) : ∃ s : Finset G, ∑ g ∈ s, (π g).app X = 𝟙 X
  one : (π 1).app (𝟙_ C) = 𝟙 _
  tensor {g h : G} {A B : C} :
    (π g).app A = 𝟙 A → (π h).app B = 𝟙 B → (π (g*h)).app (A ⊗ B) = 𝟙 _

namespace TensorGrading
variable {G C : Type*} [Group G] [Category* C] [Abelian C] [MonoidalCategory C]
    (γ : TensorGrading G C) {g h : G} {A B X Y : C}

def grade (g : G) : ObjectProperty C := fun X => (γ.π g).app X = 𝟙 X

@[reassoc] theorem natural (g : G) (f : X ⟶ Y) :
    f ≫ (γ.π g).app Y = (γ.π g).app X ≫ f := (γ.π g).naturality f

theorem disjoint (a : γ.grade g A) (b : γ.grade h B) (e : g ≠ h) (f : A ⟶ B) : f = 0 := by
  have u : f ≫ (γ.π h).app B = f := by rw [show (γ.π h).app B = 𝟙 B from b,comp_id]
  have v : (γ.π g).app A ≫ f = f := by erw [show (γ.π g).app A = 𝟙 A from a,id_comp]
  erw [← u,← v,assoc,γ.natural,← assoc,γ.orthogonal e,Limits.zero_comp]

instance (g : G) : (γ.grade g).IsClosedUnderSubobjects where
  prop_of_mono f _ a := (cancel_mono f).mp (by
    unfold grade at a
    erw [← γ.natural,a,comp_id,id_comp])

instance (g : G) : (γ.grade g).IsClosedUnderQuotients where
  prop_of_epi f _ a := (cancel_epi f).mp (by
    unfold grade at a
    erw [γ.natural,a,comp_id,id_comp])

instance (g : G) : (γ.grade g).ContainsZero where
  exists_zero := ⟨0,isZero_zero _,(isZero_zero _).eq_of_src _ _⟩

instance (g : G) : (γ.grade g).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := ⟨by
    rintro X ⟨p⟩
    apply p.isLimit.hom_ext
    intro j
    have e := p.prop_diag_obj j
    unfold grade at e
    erw [← γ.natural,e,comp_id,id_comp]⟩

instance inclusion_exact (g : G) : PreservesFiniteColimits (γ.grade g).ι := by
  have := (γ.grade g).preservesCokernels_ι
  exact Functor.preservesFiniteColimits_of_preservesCokernels _

theorem splitting (X : C) (g : G) :
    ∃ (A : C) (_ : γ.grade g A) (r : X ⟶ A) (i : A ⟶ X), r ≫ i = (γ.π g).app X := by
  obtain ⟨A,i,r,ir,ri⟩ := IsIdempotentComplete.idempotents_split X _ (γ.idem g X)
  refine ⟨A,?_,r,i,ri⟩
  have e : (γ.π g).app A ≫ i = i := by
    erw [← γ.natural,← ri,← assoc,ir,id_comp]
  unfold grade
  erw [← comp_id ((γ.π g).app A),← ir,← assoc,e]

theorem pieces (X : C) : ∃ (n : ℕ) (A : Fin n → C) (g : Fin n → G)
    (_ : ∀ i, γ.grade (g i) (A i)) (r : ∀ i, X ⟶ A i) (s : ∀ i, A i ⟶ X),
    ∑ i, r i ≫ s i = 𝟙 X := by
  classical
  obtain ⟨s,e⟩ := γ.total X
  let t := (Fintype.equivFin s).symm
  choose A a r i p using fun j => γ.splitting X (t j).val
  refine ⟨_,A,fun j => (t j).val,a,r,i,?_⟩
  simp only [p]
  exact (Equiv.sum_comp t (fun j => (γ.π j.val).app X)).trans
    ((Finset.sum_attach s (fun g => (γ.π g).app X)).trans e)

theorem detect (X : C) (g : G)
    (d : ∀ ⦃h : G⦄ ⦃A : C⦄, γ.grade h A → h ≠ g → ∀ f : A ⟶ X, f = 0) : γ.grade g X := by
  obtain ⟨n,A,t,a,r,s,e⟩ := γ.pieces X
  have u (i) : s i ≫ (γ.π g).app X = s i := by
    by_cases h : t i = g
    · have p : (γ.π g).app (A i) = 𝟙 _ := h ▸ a i
      erw [γ.natural,p,id_comp]
    · rw [d (a i) h (s i),Limits.zero_comp]
  unfold grade
  erw [← id_comp ((γ.π g).app X),← e,Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by rw [assoc,u]

variable [RigidCategory C]

theorem right_dual (a : γ.grade g A) : γ.grade g⁻¹ (Aᘁ : C) := by
  apply γ.detect
  intro h B b e f
  have t : h * g ≠ 1 := fun r => e (eq_inv_of_mul_eq_one_left r)
  apply (cancel_mono (λ_ (Aᘁ : C)).inv).mp
  apply (tensorRightHomEquiv B A (Aᘁ) (𝟙_ C)).symm.injective
  have z := γ.disjoint (g := h*g) (h := 1) (A := B ⊗ A) (B := 𝟙_ C)
    (γ.tensor (g := h) (h := g) b a) γ.one t
  exact (z _).trans (z _).symm

theorem left_dual (a : γ.grade g A) : γ.grade g⁻¹ (ᘁA : C) := by
  apply γ.detect
  intro h B b e f
  have t : g * h ≠ 1 := fun r => e (eq_inv_of_mul_eq_one_right r)
  apply (cancel_mono (ρ_ (ᘁA : C)).inv).mp
  apply (tensorLeftHomEquiv B (ᘁA) A (𝟙_ C)).symm.injective
  have z := γ.disjoint (g := g*h) (h := 1) (A := A ⊗ B) (B := 𝟙_ C)
    (γ.tensor (g := g) (h := h) a b) γ.one t
  exact (z _).trans (z _).symm

end TensorGrading
end CatLib
