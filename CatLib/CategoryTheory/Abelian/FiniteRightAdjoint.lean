/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteProjectiveGenerator
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
public import Mathlib.LinearAlgebra.Dimension.Free

/-! # Right adjoints of right exact functors with finite source (§§1.8, 7.9) -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteRightAdjoint

open CategoryTheory Limits
open scoped BigOperators
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Abelian C] [Linear k C]
  [Category* D] [Abelian D] [Linear k D]
  (F : C ⥤ D) [F.Additive] [F.Linear k]

/-- A covector on the image of a candidate representing object defines all components
of the natural transformation from its representable functor. -/
def evaluate {T : C} {n : D} (t : F.obj T ⟶ n) (X : C) : (X ⟶ T) →ₗ[k] (F.obj X ⟶ n) where
  toFun f := F.map f ≫ t
  map_add' _ _ := by simp [Preadditive.add_comp]
  map_smul' _ _ := by simp

@[simp] theorem evaluate_apply {T X : C} {n : D} (t : F.obj T ⟶ n) (f : X ⟶ T) :
    evaluate k F t X f = F.map f ≫ t := rfl

/-- Assemble maps on a finite biproduct after applying an additive functor. -/
def descMap {ι : Type} [Fintype ι] (V : ι → C) {n : D} (a : ∀ i, F.obj (V i) ⟶ n) :
    F.obj (⨁ V) ⟶ n := (F.mapBiproduct V).hom ≫ biproduct.desc a

/-- On each summand the assembled map restricts to the prescribed component. -/
theorem ι_descMap {ι : Type} [Fintype ι] (V : ι → C) {n : D}
    (a : ∀ i, F.obj (V i) ⟶ n) (i : ι) : F.map (biproduct.ι V i) ≫ descMap F V a = a i := by
  have eq : biproduct.ι (F.obj ∘ V) i ≫ (F.mapBiproduct V).inv = F.map (biproduct.ι V i) := by
    exact biproduct.ι_desc _ _
  rw [← eq, descMap, Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_desc]

/-- Maps from the image of a finite biproduct are determined by their components. -/
theorem mapBiproduct_ext {ι : Type} [Fintype ι] (V : ι → C) {n : D}
    {a b : F.obj (⨁ V) ⟶ n} (h : ∀ i, F.map (biproduct.ι V i) ≫ a = F.map (biproduct.ι V i) ≫ b) :
    a = b := by
  apply (cancel_epi (F.mapBiproduct V).inv).1
  apply biproduct.hom_ext'
  intro i
  simpa [Functor.mapBiproduct_inv, ← Category.assoc] using h i

variable [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

/-- Evaluation along a basis of the maps from a separator gives an epimorphism
from a finite direct sum of copies of the separator. -/
theorem epi_basisDesc (P X : C) (sep : IsSeparator P) :
    Epi (biproduct.desc (Module.finBasis k (P ⟶ X))) := by
  classical
  let b := Module.finBasis k (P ⟶ X)
  apply Preadditive.epi_of_cancel_zero
  intro Y f z
  apply (Preadditive.isSeparator_iff P).1 sep
  intro a
  have entry (j) : b j ≫ f = 0 := by
    simpa [b, ← Category.assoc] using congrArg (biproduct.ι (fun _ => P) j ≫ ·) z
  rw [← b.sum_repr a, Preadditive.sum_comp]
  simp [Linear.smul_comp, entry]

/-- A bijection tested on a projective generator extends to every object by a
finite biproduct presentation and its kernel. -/
private theorem bijective_of_generator [PreservesFiniteColimits F] (P : C) (sep : IsSeparator P)
    {T : C} {n : D} (t : F.obj T ⟶ n) (h : Function.Bijective (evaluate k F t P))
    (X : C) : Function.Bijective (evaluate k F t X) := by
  classical
  have inj (Y : C) : Function.Injective (evaluate k F t Y) := by
    intro a b eq
    apply sep.def
    intro g
    apply h.1
    simpa [evaluate_apply, Category.assoc] using congrArg (F.map g ≫ ·) eq
  refine ⟨inj X, ?_⟩
  intro a
  let b := Module.finBasis k (P ⟶ X)
  let V (_ : Fin (Module.finrank k (P ⟶ X))) := P
  let p : (⨁ V) ⟶ X := biproduct.desc b
  let : Epi p := epi_basisDesc k P X sep
  choose lift hl using fun i => h.2 (F.map (b i) ≫ a)
  let u : (⨁ V) ⟶ T := biproduct.desc lift
  have eq : F.map u ≫ t = F.map p ≫ a := by
    apply mapBiproduct_ext F V
    intro i
    simpa [u, p, ← F.map_comp_assoc, evaluate_apply] using hl i
  have z : kernel.ι p ≫ u = 0 := by
    apply inj (kernel p)
    simp [evaluate_apply, Category.assoc, eq, ← F.map_comp_assoc]
  refine ⟨Abelian.epiDesc p u z, (cancel_epi (F.map p)).1 ?_⟩
  simpa [evaluate_apply, ← F.map_comp_assoc] using eq

/-- Present the representing object using generators of Hom(FP,n) and the
linear relations among their evaluations on P. -/
private theorem representingPair [PreservesFiniteColimits F] (P : C) [Projective P] (n : D)
    [FiniteDimensional k (F.obj P ⟶ n)] :
    ∃ (T : C) (t : F.obj T ⟶ n), Function.Bijective (evaluate k F t P) := by
  classical
  let b := Module.finBasis k (F.obj P ⟶ n)
  let V (_ : Fin (Module.finrank k (F.obj P ⟶ n))) := P
  let T₀ := ⨁ V
  let t₀ : F.obj T₀ ⟶ n := descMap F V b
  let E := evaluate k F t₀ P
  have gen (j) : E (biproduct.ι V j) = b j := ι_descMap F V b j
  have onto : Function.Surjective E := by
    intro y
    refine ⟨∑ j, b.repr y j • biproduct.ι V j, ?_⟩
    simpa only [map_sum, map_smul, gen] using b.sum_repr y
  let R := LinearMap.ker E
  let c := Module.finBasis k R
  let W (_ : Fin (Module.finrank k R)) := P
  let r : (⨁ W) ⟶ T₀ := biproduct.desc (fun i => (c i : P ⟶ T₀))
  have z : F.map r ≫ t₀ = 0 := by
    apply mapBiproduct_ext F W
    intro i
    rw [← F.map_comp_assoc, comp_zero]
    change F.map (biproduct.ι W i ≫ biproduct.desc _) ≫ t₀ = 0
    rw [biproduct.ι_desc]
    exact (c i).property
  let T := cokernel r
  let p := cokernel.π r
  obtain ⟨t, ht⟩ := CokernelCofork.IsColimit.desc' (isColimitOfHasCokernelOfPreservesColimit F r) t₀ z
  change F.map p ≫ t = t₀ at ht
  have rel (q : R) : (q : P ⟶ T₀) ≫ p = 0 := by
    have eq (j) : (c j : P ⟶ T₀) ≫ p = 0 := by
      have h : (biproduct.ι W j ≫ r) ≫ p = 0 := by rw [Category.assoc, cokernel.condition, comp_zero]
      simpa only [r, biproduct.ι_desc] using h
    have bq := congrArg (fun a : R => (a : P ⟶ T₀) ≫ p) (c.sum_repr q)
    simpa only [Submodule.coe_sum, SetLike.val_smul, Preadditive.sum_comp, Linear.smul_comp, eq, smul_zero, Finset.sum_const_zero] using bq.symm
  have comm (q : P ⟶ T₀) : evaluate k F t P (q ≫ p) = E q := by
    simp [E, Category.assoc, ht]
  refine ⟨T, t, ?_, ?_⟩
  · apply (injective_iff_map_eq_zero _).2
    intro x hx
    let q := Projective.factorThru x p
    have hq : q ≫ p = x := Projective.factorThru_comp _ _
    exact hq ▸ rel ⟨q, (comm q).symm.trans (hq ▸ hx)⟩
  · intro y
    obtain ⟨q, hq⟩ := onto y
    exact ⟨q ≫ p, (comm q).trans hq⟩

/-- A projective generator suffices to represent Hom(F−,n) when its value on
that generator is finite dimensional. -/
theorem representable_of_separator [PreservesFiniteColimits F] (P : C) [Projective P]
    (sep : IsSeparator P) (n : D) [FiniteDimensional k (F.obj P ⟶ n)] :
    ∃ T, Nonempty ((F.op ⋙ yoneda.obj n).RepresentableBy T) := by
  obtain ⟨T, t, ht⟩ := representingPair k F P n
  refine ⟨T, ⟨{
    homEquiv := fun {X} => Equiv.ofBijective (evaluate k F t X) (bijective_of_generator k F P sep t ht X)
    homEquiv_comp := fun f g => ?_ }⟩⟩
  change F.map (f ≫ g) ≫ t = F.map f ≫ F.map g ≫ t
  rw [F.map_comp, Category.assoc]

omit [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] in
/-- A linear right exact functor with finite abelian source represents each
presheaf X ↦ Hom(FX,n) in the source category. -/
theorem representable [FiniteAbelianCategory k C] [LocallyFinite k D] [PreservesFiniteColimits F] (n : D) :
    ∃ T, Nonempty ((F.op ⋙ yoneda.obj n).RepresentableBy T) := by
  obtain ⟨P, proj, sep⟩ := FiniteAbelianCategory.exists_projective_separator (C := C) k
  exact representable_of_separator k F P sep n

omit [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] in
theorem isLeftAdjoint [FiniteAbelianCategory k C] [LocallyFinite k D] [PreservesFiniteColimits F] :
    F.IsLeftAdjoint := by
  apply Functor.isLeftAdjoint_of_rightAdjointObjIsDefined_eq_top
  funext n
  apply propext
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  obtain ⟨T, ⟨h⟩⟩ := representable k F n
  exact h.isRepresentable

end CatLib.FiniteRightAdjoint
