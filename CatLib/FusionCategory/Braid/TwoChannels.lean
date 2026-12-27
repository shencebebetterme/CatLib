/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:40:43 +08:00
-/
module

public import CatLib.FusionCategory.Braid.FourStrands

/-!
# The bracket relation from two fusion channels

For a nonzero self-dual object whose tensor square has a two-dimensional
endomorphism algebra, the identity and the cup-cap operator span this
algebra when the squared loop value is different from one. The hexagon
and naturality at the cup then force the Kauffman bracket coefficients.
-/

@[expose] public section
noncomputable section
namespace CatLib.ArtinBraid.Kauffman
open CategoryTheory MonoidalCategory BraidedCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] {V : C} [ExactPairing V V]
  {k : Type*} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {δ : k}

theorem span_cupCap (hloop : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C))
    (hV : 𝟙 V ≠ 0) (hδ : δ ^ 2 ≠ 1) (rank : Module.finrank k (V ⊗ V ⟶ V ⊗ V) = 2)
    (f : V ⊗ V ⟶ V ⊗ V) : ∃ x y : k, f = x • 𝟙 _ + y • (ε_ V V ≫ η_ V V) := by
  let : FiniteDimensional k (V ⊗ V ⟶ V ⊗ V) := Module.finite_of_finrank_pos (by rw [rank]; decide)
  have top := (independent_cupCap hloop hV hδ).span_eq_top_of_card_eq_finrank' (by simp [rank])
  rw [Matrix.range_cons,Matrix.range_cons,Matrix.range_empty,Set.union_empty,Set.singleton_union] at top
  obtain ⟨x,y,e⟩ := Submodule.mem_span_pair.mp
    (show f ∈ Submodule.span k {𝟙 (V ⊗ V),ε_ V V ≫ η_ V V} by rw [top]; trivial)
  exact ⟨x,y,e.symm⟩

variable [BraidedCategory C]

omit [Preadditive C] in
theorem slide_cup (X : C) [ExactPairing X X] :
    (cupRight X ≫ (β_ X X).hom ▷ X) ≫ (α_ X X X).hom ≫
      X ◁ (β_ X X).hom ≫ (α_ X X X).inv = cupLeft X := by
  unfold cupRight cupLeft
  simp only [Category.assoc]
  rw [← braiding_tensor_right_hom,braiding_naturality_right,
    braiding_tensorUnit_right,Category.assoc,Iso.inv_hom_id_assoc]

/-- Naturality of the braiding applied to the cup determines both
coefficients of the braiding on two identical strands. -/
theorem exists_bracket (hloop : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C))
    (hV : 𝟙 V ≠ 0) (hδ : δ ^ 2 ≠ 1) (rank : Module.finrank k (V ⊗ V ⟶ V ⊗ V) = 2) :
    ∃ A : k, A ≠ 0 ∧ δ = -(A ^ 2) - A⁻¹ ^ 2 ∧
      (β_ V V).hom = A • 𝟙 _ + A⁻¹ • (ε_ V V ≫ η_ V V) := by
  obtain ⟨x,y,hβ⟩ := span_cupCap hloop hV hδ rank (β_ V V).hom
  have h := slide_cup V
  rw [hβ,assoc_whiskerLeft_assoc] at h
  simp only [MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight,
    id_whiskerRight,Preadditive.comp_add,Linear.comp_smul,Category.comp_id,
    cupRight_comp_cupCap] at h
  simp only [Preadditive.add_comp,Linear.smul_comp,
    cupLeft_comp_assoc_cupCap,cupRight_comp_assoc_cupCap hloop,smul_smul,
    smul_add] at h
  have zero : (x*y-1) • cupLeft V + (x^2+x*y*δ+y^2) • cupRight V = 0 := by
    rw [← sub_eq_zero] at h
    convert h using 1
    module
  obtain ⟨e₁,e₂⟩ := eq_zero_of_smul_cupLeft_add_smul_cupRight hloop hV hδ zero
  have ex : x ≠ 0 := by intro hx; simp [hx] at e₁
  have hy : y = x⁻¹ := by
    apply mul_left_cancel₀ ex
    rw [mul_inv_cancel₀ ex, sub_eq_zero.mp e₁]
  refine ⟨x,ex,?_,by rwa [← hy]⟩
  rw [← hy]
  rw [sub_eq_zero.mp e₁,one_mul] at e₂
  linear_combination e₂

end CatLib.ArtinBraid.Kauffman
