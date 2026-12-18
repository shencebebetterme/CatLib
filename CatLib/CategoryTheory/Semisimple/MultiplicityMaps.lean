/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:45:24 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.Multiplicity
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # Recovering morphisms and composition from multiplicity spaces -/

@[expose] public section
noncomputable section
namespace CatLib.Semisimple
open CategoryTheory Category Limits
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] {X Y Z : C}
attribute [local instance] Abelian.hasFiniteBiproducts

/-- A split presentation through finitely many copies of X. -/
def Copies (X Y : C) : Prop :=
  ∃ (n : ℕ) (p : Fin n → (Y ⟶ X)) (i : Fin n → (X ⟶ Y)), ∑ j, p j ≫ i j = 𝟙 Y

theorem Copies.of_support (ss : IsFiniteSemisimple Y)
    (h : ∀ (V : C) [Simple V] (i : V ⟶ Y), i ≠ 0 → Nonempty (V ≅ X)) :
    Copies X Y := by
  obtain ⟨n,v,⟨e⟩⟩ := ss.exists_rep_decomposition
  let V (j : Fin n) := (v j).rep
  have hit (j : Fin n) : Nonempty (V j ≅ X) := by
    apply h (V j) (biproduct.ι V j ≫ e.inv)
    exact fun z => Simple.not_isZero (V j) (IsZero.of_mono_eq_zero _ z)
  let t (j : Fin n) := Classical.choice (hit j)
  refine ⟨n,fun j => e.hom ≫ biproduct.π V j ≫ (t j).hom,
    fun j => (t j).inv ≫ biproduct.ι V j ≫ e.inv,?_⟩
  simp only [assoc,Iso.hom_inv_id_assoc,← Preadditive.comp_sum]
  simp_rw [← assoc (biproduct.π V _) (biproduct.ι V _) e.inv]
  rw [← Preadditive.sum_comp,biproduct.total,id_comp,Iso.hom_inv_id]

theorem Copies.ext (h : Copies X Y) {f g : Y ⟶ Z}
    (eq : ∀ i : X ⟶ Y, i ≫ f = i ≫ g) : f = g := by
  obtain ⟨n,p,i,w⟩ := h
  rw [← id_comp f,← id_comp g,← w,Preadditive.sum_comp,Preadditive.sum_comp]
  simp only [assoc,eq]

theorem Copies.map (h : Copies X Y) (F : C ⥤ C) [F.Additive] : Copies (F.obj X) (F.obj Y) := by
  obtain ⟨n,p,i,w⟩ := h
  exact ⟨n,fun j => F.map (p j),fun j => F.map (i j), by
    simp only [← F.map_comp,← F.map_sum,w,F.map_id]⟩

variable {k : Type*} [Field k] [IsAlgClosed k] [Linear k C] [Simple X]
    [FiniteDimensional k (X ⟶ X)]

theorem Copies.lift (h : Copies X Y) (t : (X ⟶ Y) →ₗ[k] (X ⟶ Z)) :
    ∃ u : Y ⟶ Z, ∀ f, f ≫ u = t f := by
  obtain ⟨n,p,i,w⟩ := h
  refine ⟨∑ j, p j ≫ t (i j),fun f => ?_⟩
  conv => rhs; arg 2; rw [← comp_id f,← w,Preadditive.comp_sum]
  rw [Preadditive.comp_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨r,hr⟩ := endomorphism_simple_eq_smul_id k (f ≫ p j)
  rw [← assoc,← assoc,← hr,Linear.smul_comp,Linear.smul_comp,id_comp,id_comp,map_smul]

/-- A linear functor applied to the first multiplicity factor, followed
by composition, gives an isomorphism if Y consists of copies of X. -/
theorem Copies.tensor_bijective (h : Copies X Y) (G : C ⥤ C) [G.Additive] [G.Linear k]
    (L : ((X ⟶ Y) ⊗[k] (Z ⟶ G.obj X)) →ₗ[k] (Z ⟶ G.obj Y))
    (eq : ∀ f g, L (f ⊗ₜ[k] g) = g ≫ G.map f) : Function.Bijective L := by
  obtain ⟨n,p,i,w⟩ := h
  let R : (Z ⟶ G.obj Y) →ₗ[k] ((X ⟶ Y) ⊗[k] (Z ⟶ G.obj X)) :=
    ∑ j, (TensorProduct.mk k _ _ (i j)).comp (Linear.rightComp k _ (G.map (p j)))
  have r (a : Z ⟶ G.obj Y) : R a = ∑ j, i j ⊗ₜ[k] (a ≫ G.map (p j)) := by
    unfold R
    rw [LinearMap.sum_apply]
    rfl
  have left : Function.LeftInverse R L := by
    suffices R.comp L = LinearMap.id from fun a => LinearMap.congr_fun this a
    apply TensorProduct.ext'
    intro f g
    change R (L (f ⊗ₜ[k] g)) = f ⊗ₜ[k] g
    rw [eq,r]
    conv => rhs; lhs; rw [← comp_id f,← w,Preadditive.comp_sum]
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨a,ha⟩ := endomorphism_simple_eq_smul_id k (f ≫ p j)
    rw [assoc,← G.map_comp,← assoc f,← ha,G.map_smul,G.map_id,Linear.comp_smul,
      comp_id,Linear.smul_comp,id_comp,TensorProduct.smul_tmul]
  have right : Function.RightInverse R L := by
    intro a
    rw [r,map_sum]
    simp only [eq,assoc,← G.map_comp,← Preadditive.comp_sum,← G.map_sum,w,G.map_id,comp_id]
  exact ⟨left.injective,right.surjective⟩

end CatLib.Semisimple
