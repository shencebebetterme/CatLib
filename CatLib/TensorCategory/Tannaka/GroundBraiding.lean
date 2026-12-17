/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:35:05 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.GroundParity

/-! # Descent of the Koszul braiding and the super fiber functor -/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka.GroundBasis

open CategoryTheory Limits MonoidalCategory Module Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct
open FieldExtension
set_option backward.isDefEq.respectTransparency false
universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
    {C : Type*} [Category* C] [MonoidalCategory C]
    {F : C ⥤ ModuleCat.{u} K} [F.Monoidal] {z : TensorAut F} (D : GroundBasis k F z)

local notation "E" => FieldExtension.extension k K

attribute [local instance] FieldExtension.faithful FieldExtension.linear FieldExtension.exact

theorem sign_ground (V W : ModuleCat.{u} K) (p : V ⟶ V) (q : W ⟶ W) :
    Parity.sign k p q = Parity.sign K p q := by
  have e (u : V ⟶ V) : (2 : k)⁻¹ • u = (2 : K)⁻¹ • u := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    change algebraMap k K ((2 : k)⁻¹) • u v = (2 : K)⁻¹ • u v
    rw [map_inv₀,map_ofNat]
  rw [Parity.sign,Parity.sign,Parity.even,Parity.odd,Parity.even,Parity.odd,e,e]

theorem extend_sign (V W : ModuleCat.{u} k) (p : V ⟶ V) (q : W ⟶ W) :
    μ E V W ≫ (E).map (Parity.sign k p q) =
      Parity.sign K ((E).map p) ((E).map q) ≫ μ E V W := by
  let : (E).Additive := Functor.additive_of_preserves_binary_products _
  rw [Parity.map_sign,sign_ground (k := k)]

variable [Abelian C] [Linear k C] [BraidedCategory C] (h : IsSuperFiberFunctorOver k F z)

include h in
theorem braided_extended (X Y : C) :
    μ (D.functor ⋙ E) X Y ≫ (D.functor ⋙ E).map (β_ X Y).hom =
      (Parity.sign K ((E).map (D.grading X)) ((E).map (D.grading Y)) ≫
        (β_ ((D.functor ⋙ E).obj X) ((D.functor ⋙ E).obj Y)).hom) ≫
          μ (D.functor ⋙ E) Y X := by
  have s := Parity.sign_natural K _ _ _ _ _ _
    (D.grading_comparison X).symm (D.grading_comparison Y).symm
  apply (cancel_mono (D.comparison.hom.app (Y ⊗ X))).mp
  rw [Category.assoc,D.comparison.hom.naturality,← Category.assoc,
    NatTrans.IsMonoidal.tensor,Category.assoc,h.braided,Category.assoc,
    ← Category.assoc,s,Category.assoc,BraidedCategory.braiding_naturality_assoc]
  simp only [Category.assoc,NatTrans.IsMonoidal.tensor]

include h in
theorem braided (X Y : C) :
    μ D.functor X Y ≫ D.functor.map (β_ X Y).hom =
      (Parity.sign k (D.grading X) (D.grading Y) ≫
        (β_ (D.functor.obj X) (D.functor.obj Y)).hom) ≫ μ D.functor Y X := by
  apply (E).map_injective
  apply (cancel_epi (μ E (D.functor.obj X) (D.functor.obj Y))).mp
  rw [(E).map_comp,(E).map_comp,(E).map_comp,← Category.assoc,
    ← comp_μ,← Functor.comp_map,D.braided_extended h,comp_μ]
  simp only [Category.assoc,Functor.comp_obj,reassoc_of% extend_sign,
    reassoc_of% FieldExtension.braiding]

/-- A rational basis descends a super fiber functor to the base field. -/
theorem superFiberFunctor (h : IsSuperFiberFunctorOver k F z) :
    IsSuperFiberFunctor D.functor (D.involution h.square) := by
  let := h.linear
  let := h.faithful
  let := h.preservesFiniteLimits
  let := h.preservesFiniteColimits
  exact ⟨⟨inferInstance,inferInstance,inferInstance,inferInstance,D.finite⟩,
    D.involution_square h.square,D.braided h⟩

end CatLib.Tannaka.GroundBasis
