/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:47:22 +08:00
-/
module

public import CatLib.TensorCategory.Grading.Clifford.Strong

/-! # The product condition and one-sided inverses

The endomorphism hypothesis only needs to be used for the decomposition of the
unit. We need no finiteness or rigidity to obtain right inverses.
-/
@[expose] public section
noncomputable section
namespace CatLib.TensorGrading
open CategoryTheory Category Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {G C M : Type*} [Group G] [Category* C] [Abelian C] [MonoidalCategory C]
  [Category* M] [Abelian M] [MonoidalLeftAction C M]
  {γ : TensorGrading G C} {g h : G} {X Y : C} {m n : M}


def Products (γ : TensorGrading G C) : Prop :=
  ∀ g h : G, ∀ Z : C, γ.grade (g*h) Z →
    ∃ (n : ℕ) (U V : Fin n → C), (∀ i, γ.grade g (U i)) ∧ (∀ i, γ.grade h (V i)) ∧
      Nonempty (Z ≅ ⨁ fun i => U i ⊗ V i)

theorem Strong.products (s : γ.Strong) : γ.Products := by
  intro g h Z p
  have v : γ.grade h (s.back g ⊗ Z) := by simpa [grade] using γ.tensor (s.second g) p
  exact ⟨1,fun _ => _,fun _ => _,fun _ => s.first g,fun _ => v,
    ⟨(λ_ Z).symm ≪≫ ((s.cancel g).symm ▷ᵢ Z) ≪≫ α_ _ _ _ ≪≫
      (biproductUniqueIso (fun _ : Fin 1 => s.front g ⊗ (s.back g ⊗ Z))).symm⟩⟩

theorem products_iff (k : Type*) [Field k] [Linear k C]
    (one : Module.finrank k (𝟙_ C ⟶ 𝟙_ C) = 1) :
    γ.Products ↔ γ.Strong := by
  refine ⟨fun s g => ?_,Strong.products⟩
  obtain ⟨n,U,V,a,b,⟨e⟩⟩ := s g g⁻¹ _ (by rw [mul_inv_cancel]; exact γ.one)
  let Z (i : Fin n) := U i ⊗ V i
  have : Nontrivial (𝟙_ C ⟶ 𝟙_ C) := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨f,hf⟩ := exists_ne (0 : 𝟙_ C ⟶ 𝟙_ C)
  have nz : 𝟙 (𝟙_ C) ≠ 0 := fun h => hf (by rw [← id_comp f,h,zero_comp])
  obtain ⟨i,hi⟩ : ∃ i, biproduct.ι Z i ≫ e.inv ≠ 0 := by
    by_contra! h
    have z : e.inv = 0 := biproduct.hom_ext' _ _ (fun i => by rw [comp_zero]; exact h i)
    exact nz (by rw [← e.hom_inv_id,z,comp_zero])
  let j := biproduct.ι Z i ≫ e.inv
  let r := e.hom ≫ biproduct.π Z i
  have t : j ≫ r = 𝟙 _ := by simp [j,r]
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' _ nz).mp one (r ≫ j)
  have h : c = 1 := by
    apply smul_left_injective k hi
    change c • j = (1 : k) • j
    rw [one_smul,← comp_id j,← Linear.comp_smul,hc,← assoc,t,id_comp,comp_id]
  rw [h,one_smul] at hc
  exact ⟨_,_,a i,b i,⟨⟨j,r,t,hc.symm⟩⟩⟩

end CatLib.TensorGrading
