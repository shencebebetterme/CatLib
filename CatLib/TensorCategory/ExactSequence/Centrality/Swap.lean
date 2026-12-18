/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 13:20:57 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Centrality.Recognition

/-! # Descent of the canonical crossing on trivial objects -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
namespace TensorFunctor

section
variable {D : Type*} [Category* D] [MonoidalCategory D] {V Y : D}

def Swaps (f : V ⊗ Y ⟶ Y ⊗ V) : Prop :=
  ∀ p : V ⟶ 𝟙_ D, f ≫ Y ◁ p ≫ (ρ_ Y).hom = p ▷ Y ≫ (λ_ Y).hom

theorem Swaps.conjugate {V' Y' : D} (i : V' ≅ V) (j : Y' ≅ Y)
    {f : V ⊗ Y ⟶ Y ⊗ V} (h : Swaps f) :
    Swaps ((i.hom ⊗ₘ j.hom) ≫ f ≫ (j.inv ⊗ₘ i.inv)) := by
  intro p
  rw [assoc,assoc,tensorHom_comp_whiskerLeft_assoc,tensorHom_def' j.inv,assoc,
    rightUnitor_naturality,← assoc f,← assoc (f ≫ _)]
  rw [assoc f,h]
  rw [MonoidalCategory.tensorHom_def,assoc,assoc,whisker_exchange_assoc,
    leftUnitor_naturality_assoc,← comp_whiskerRight_assoc,i.hom_inv_id_assoc,
    j.hom_inv_id,comp_id]

end

section
variable (k : Type*) [Field k] {D : Type*} [Category* D] [TensorCategory k D] {V Y : D}

theorem Swaps.unique (v : IsSumOfTensorUnits V) {f g : V ⊗ Y ⟶ Y ⊗ V}
    (hf : Swaps f) (hg : Swaps g) : f = g := by
  obtain ⟨n,⟨i⟩⟩ := v
  let R := tensorLeft Y
  apply (cancel_mono (R.map i.hom ≫ (R.mapBiproduct _).hom)).mp
  apply biproduct.hom_ext
  intro t
  simp only [assoc,Functor.mapBiproduct_hom]
  erw [biproduct.lift_π,← R.map_comp]
  apply (cancel_mono (ρ_ Y).hom).mp
  simp only [assoc]
  exact (hf _).trans (hg _).symm

include k in
theorem exists_swap (v : IsSumOfTensorUnits V) (Y : D) :
    ∃ f : V ⊗ Y ⟶ Y ⊗ V, Swaps f := by
  obtain ⟨n,⟨i⟩⟩ := v
  let U := RelativeCenter.forget (𝟭 D)
  let Z := fun _ : Fin n => 𝟙_ (RelativeCenter (𝟭 D))
  let B := ⨁ Z
  have t : IsSumOfTensorUnits B := IsSumOfTensorUnits.sum (V := Z) fun _ => IsSumOfTensorUnits.unit
  let j : V ≅ B.1 := i ≪≫ (U.mapBiproduct Z).symm
  have h : Swaps (Y := Y) (V := B.1) (B.2.β Y).hom := by
    intro p
    obtain ⟨q,e⟩ := RelativeCenter.full_trivial k t IsSumOfTensorUnits.unit p
    change q.f = p at e
    subst p
    have l := q.comm Y
    change q.f ▷ Y ≫ (λ_ Y).hom ≫ (ρ_ Y).inv = (B.2.β Y).hom ≫ Y ◁ q.f at l
    rw [← assoc,← l,assoc,assoc,Iso.inv_hom_id,comp_id]
  exact ⟨_,h.conjugate j (Iso.refl _)⟩

end

namespace Equivariant
open EquivariantObject
variable (k : Type*) [Field k] {D G : Type*} [Category* D] [TensorCategory k D]
    [Group G] [CategoricalGroupAction G D] [MonoidalGroupAction G D]

include k in
theorem swap (X Y : EquivariantObject G D) (t : IsSumOfTensorUnits X.obj) :
    ∃ f : X ⊗ Y ⟶ Y ⊗ X, Swaps (Y := Y.obj) (V := X.obj) f.hom := by
  obtain ⟨f,h⟩ := exists_swap k t Y.obj
  refine ⟨⟨f,fun g => (invariant_iff g (X ⊗ Y) (Y ⊗ X) f).mp ?_⟩,h⟩
  apply Swaps.unique k t _ h
  intro p
  let I := 𝟙_ (EquivariantObject G D)
  let q := translate g⁻¹ X I p
  have e : translate g X I q = p := by
    unfold q
    rw [← translate_mul,mul_inv_cancel,translate_one]
  have w := congrArg (translate g (X ⊗ Y) Y) (h q)
  change translate g (X ⊗ Y) Y (f ≫ Y.obj ◁ q ≫ (ρ_ Y).hom.hom) =
    translate g (X ⊗ Y) Y (q ▷ Y.obj ≫ (λ_ Y).hom.hom) at w
  erw [translate_comp g _ (Y ⊗ X),translate_comp g _ (Y ⊗ I),translate_comp g _ (I ⊗ Y),
    translate_left g Y X I,translate_right g X I Y,translate_hom,translate_hom,e] at w
  exact w

end Equivariant
end TensorFunctor
end CatLib
