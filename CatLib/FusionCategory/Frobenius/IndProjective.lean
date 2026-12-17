/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:13:29 +08:00
-/
module

public import CatLib.CategoryTheory.Ind.Linear
public import CatLib.FusionCategory.IsotypicBasis
public import CatLib.CategoryTheory.Abelian.SimpleEquivalence
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Simple multiplicity spaces in the ind-completion

For the semisimple ind-category of §2 of Hexagon 2612.01644v2, arbitrary
families of linear maps on the simple multiplicity spaces assemble into
unique morphisms. Thus monomorphisms split without any finiteness
condition on those spaces, and every ind-object is projective.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory Limits IndTensor
open scoped IndTensor
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable (k : Type*) [Field k] {C : Type*} [SmallCategory C] [FusionCategory k C]
    {X Y : Ind C}
local notation "J" => Ind.yoneda (C := C)

/-- Choose simple columns and rows resolving the identity of a finite object. -/
private theorem simple_resolution (A : C) :
    ∃ (n : ℕ) (v : Fin n → SimpleClass C)
      (p : ∀ j, A ⟶ (v j).rep) (q : ∀ j, (v j).rep ⟶ A),
      ∑ j, p j ≫ q j = 𝟙 A := by
  obtain ⟨n,v,⟨e⟩⟩ := (IsMultifusionCategory.semisimple (k := k) A).exists_rep_decomposition
  let W := fun j => (v j).rep
  refine ⟨n, v, fun j => e.hom ≫ biproduct.π W j,
    fun j => biproduct.ι W j ≫ e.inv, ?_⟩
  simp only [Category.assoc, ← Preadditive.comp_sum]
  simp only [← Category.assoc, ← Preadditive.sum_comp]
  rw [biproduct.total, Category.comp_id, Iso.hom_inv_id]

/-- Testing against simple summands suffices on any representable. -/
theorem ind_representable_ext {A : C} {f g : (J).obj A ⟶ X}
    (h : ∀ (i : SimpleClass C) (u : i.rep ⟶ A), (J).map u ≫ f = (J).map u ≫ g) :
    f = g := by
  obtain ⟨n, v, p, q, hp⟩ := simple_resolution k A
  have eq (x : (J).obj A ⟶ X) : ∑ j, (J).map (p j) ≫ (J).map (q j) ≫ x = x := by
    simp only [← Functor.map_comp_assoc, ← Preadditive.sum_comp, ← Functor.map_sum, hp,
      (J).map_id, Category.id_comp]
  exact (eq f).symm.trans <| (Finset.sum_congr rfl
    (fun j _ => congrArg ((J).map (p j) ≫ ·) (h (v j) (q j)))).trans (eq g)

/-- Simple representables detect equality of arbitrary arrows. -/
theorem ind_simple_ext {f g : X ⟶ Y}
    (h : ∀ (i : SimpleClass C) (x : (J).obj i.rep ⟶ X), x ≫ f = x ≫ g) : f = g := by
  apply IndTensor.hom_ext
  intro A x
  apply ind_representable_ext k
  intro i u
  rw [← Category.assoc, ← Category.assoc, h]

variable [IsAlgClosed k]

/-- The only changes of representative to check are zero maps and
scalar endomorphisms, so arbitrary linear maps on simple points suffice. -/
private theorem natural_on_simples
    (r : ∀ i : SimpleClass C, ((J).obj i.rep ⟶ X) →ₗ[k] ((J).obj i.rep ⟶ Y))
    (i j : SimpleClass C) (u : i.rep ⟶ j.rep) (x : (J).obj j.rep ⟶ X) :
    (J).map u ≫ r j x = r i ((J).map u ≫ x) := by
  by_cases hz : u = 0
  · rw [hz, Functor.map_zero, zero_comp, zero_comp, map_zero]
  have he := SimpleClass.eq_of_nonzero_to_iso_rep (i := i) (j := j) (Iso.refl _) u hz
  subst j
  rw [← Semisimple.simpleScalar_smul_id k u, Functor.map_smul, (J).map_id,
    Linear.smul_comp, Linear.smul_comp, Category.id_comp, Category.id_comp, map_smul]

/-- Existence half of the description of maps by their simple components. -/
theorem ind_exists_of_simple_points
    (r : ∀ i : SimpleClass C, ((J).obj i.rep ⟶ X) →ₗ[k] ((J).obj i.rep ⟶ Y)) :
    ∃ f : X ⟶ Y, ∀ (i : SimpleClass C) (x : (J).obj i.rep ⟶ X), x ≫ f = r i x := by
  choose n v p q hp using simple_resolution (C := C) k
  let s (A : C) (x : (J).obj A ⟶ X) :=
    ∑ j, (J).map (p A j) ≫ r (v A j) ((J).map (q A j) ≫ x)
  have pre {A : C} (i : SimpleClass C) (u : i.rep ⟶ A) (x : (J).obj A ⟶ X) :
      (J).map u ≫ s A x = r i ((J).map u ≫ x) := by
    unfold s
    rw [Preadditive.comp_sum]
    apply Eq.trans (b := ∑ j, r i ((J).map (u ≫ p A j ≫ q A j) ≫ x))
    · apply Finset.sum_congr rfl
      intro j _
      rw [← Functor.map_comp_assoc, natural_on_simples, ← Functor.map_comp_assoc, Category.assoc]
    · rw [← map_sum, ← Preadditive.sum_comp, ← Functor.map_sum, ← Preadditive.comp_sum,
        hp, Category.comp_id]
  have compat (A B : C) (f : A ⟶ B) (x : (J).obj B ⟶ X) :
      (J).map f ≫ s B x = s A ((J).map f ≫ x) := by
    apply ind_representable_ext k
    intro i u
    rw [← Functor.map_comp_assoc, pre, pre, Functor.map_comp_assoc]
  refine ⟨IndTensor.desc s compat, fun i x => ?_⟩
  rw [IndTensor.comp_desc]
  simpa only [(J).map_id, Category.id_comp] using pre i (𝟙 _) x

/-- Arrows of ind-objects are independent linear maps on the simple
multiplicity spaces, with no dimension bounds. -/
def indSimpleHomEquiv (X Y : Ind C) : (X ⟶ Y) ≃ₗ[k]
    ∀ i : SimpleClass C, ((J).obj i.rep ⟶ X) →ₗ[k] ((J).obj i.rep ⟶ Y) := by
  let e : (X ⟶ Y) →ₗ[k] ∀ i : SimpleClass C,
      ((J).obj i.rep ⟶ X) →ₗ[k] ((J).obj i.rep ⟶ Y) :=
    LinearMap.pi fun i => (Linear.comp (S := k) ((J).obj i.rep) X Y).flip
  apply LinearEquiv.ofBijective e
  constructor
  · intro f g h
    exact ind_simple_ext k fun i x => LinearMap.congr_fun (congrFun h i) x
  · intro r
    obtain ⟨f,hf⟩ := ind_exists_of_simple_points k r
    exact ⟨f, funext fun i => LinearMap.ext (hf i)⟩

@[simp] theorem indSimpleHomEquiv_apply (f : X ⟶ Y) (i : SimpleClass C)
    (x : (J).obj i.rep ⟶ X) : indSimpleHomEquiv k X Y f i x = x ≫ f := rfl

include k

/-- Every mono splits by choosing independent linear retractions
on simple multiplicity spaces. -/
theorem ind_isSplitMono (f : X ⟶ Y) [Mono f] : IsSplitMono f := by
  let a (i : SimpleClass C) := Linear.rightComp k ((J).obj i.rep) f
  have inj (i) : Function.Injective (a i) := fun _ _ h => (cancel_mono f).mp h
  choose r hr using fun i => (a i).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (inj i))
  obtain ⟨g,hg⟩ := ind_exists_of_simple_points k r
  refine IsSplitMono.mk' ⟨g, ind_simple_ext k ?_⟩
  intro i x
  rw [Category.comp_id, ← Category.assoc, hg]
  exact LinearMap.congr_fun (hr i) x

/-- Descend the complementary projector to a section of an epimorphism. -/
theorem ind_isSplitEpi (f : X ⟶ Y) [Epi f] : IsSplitEpi f := by
  let := ind_isSplitMono k (kernel.ι f)
  let e := 𝟙 X - retraction (kernel.ι f) ≫ kernel.ι f
  have he : kernel.ι f ≫ e = 0 := by
    unfold e
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
      IsSplitMono.id, Category.id_comp, sub_self]
  refine IsSplitEpi.mk' ⟨Abelian.epiDesc f e he, (cancel_epi f).mp ?_⟩
  rw [Category.comp_id, Abelian.comp_epiDesc_assoc]
  simp [e, Preadditive.sub_comp]

/-- Every ind-object of a split fusion category is projective. -/
theorem ind_projective (X : Ind C) : Projective X where
  factors f e _ := by
    let := ind_isSplitEpi k e
    exact ⟨f ≫ section_ e, by rw [Category.assoc, IsSplitEpi.id, Category.comp_id]⟩

/-- Every ind-object is also injective. -/
theorem ind_injective (X : Ind C) : Injective X where
  factors f i _ := by
    let := ind_isSplitMono k i
    exact ⟨retraction i ≫ f, by rw [← Category.assoc, IsSplitMono.id, Category.id_comp]⟩

end CatLib.Frobenius
