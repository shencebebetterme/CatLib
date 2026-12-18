/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:27:58 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.HopfPresentation

/-! # A projective separator for the kernel -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

theorem IsSumOfTensorUnits.ext {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
    {X Y : C} (t : IsSumOfTensorUnits X) {f g : X ⟶ Y}
    (h : ∀ p : 𝟙_ C ⟶ X, p ≫ f = p ≫ g) : f = g := by
  obtain ⟨n,⟨e⟩⟩ := t
  apply (cancel_epi e.inv).mp
  apply biproduct.hom_ext'
  intro j
  simpa using h (biproduct.ι (fun _ : Fin n => 𝟙_ C) j ≫ e.inv)

theorem IsSumOfTensorUnits.split {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
    [Simple (𝟙_ C)] {X Y : C} (t : IsSumOfTensorUnits X) (len : HasFiniteLength Y)
    (p : X ⟶ Y) [Epi p] : IsSplitEpi p := by
  obtain ⟨n,e⟩ := t
  have ss : IsFiniteSemisimple X := ⟨n,fun _ => 𝟙_ C,fun _ => inferInstance,e⟩
  exact (ss.quotient p len).2

namespace TensorExactSequence
variable (k : Type*) [Field k] {B C D : Type*} [Category* B] [Category* C] [Category* D]
    [TensorCategory k B] [TensorCategory k C] [TensorCategory k D]
    {i : B ⥤ C} {F : C ⥤ D} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    [F.Additive] [F.Monoidal] [IsTensorFunctor k F] (s : TensorExactSequence i F)

include s in
/-- A kernel object representing the fiber functor is a projective separator. -/
theorem projectiveSeparator {P : B} (u : 𝟙_ D ⟶ F.obj (i.obj P))
    (h : ∀ X : B, Function.Bijective (fun f : P ⟶ X => u ≫ F.map (i.map f))) :
    Projective P ∧ IsSeparator P := by
  let := TensorFunctor.colimits k (F := F)
  let := TensorFunctor.colimits k (F := i)
  let : Simple (𝟙_ D) := RingCategory.simpleUnit k
  constructor
  · constructor
    intro X Y f p ep
    let q := F.map (i.map p)
    let := (s.trivial X).split (LocallyFinite.finite_length (k := k) _) q
    obtain ⟨g,e⟩ := (h X).surjective ((u ≫ F.map (i.map f)) ≫ section_ q)
    refine ⟨g,(h Y).injective ?_⟩
    rw [i.map_comp,F.map_comp,← Category.assoc]
    change u ≫ F.map (i.map g) = _ at e
    rw [e,Category.assoc _ (section_ q)]
    change (_ ≫ section_ q ≫ q) = _
    rw [IsSplitEpi.id,Category.comp_id]
  · apply (Preadditive.isSeparator_iff _).mpr
    intro X Y f z
    apply i.map_injective
    apply F.map_injective
    apply (s.trivial X).ext
    intro p
    obtain ⟨g,rfl⟩ := (h X).surjective p
    simp only [Category.assoc,← F.map_comp,← i.map_comp,z,comp_zero]

include s in
/-- Proposition 2.15, existence of the left adjoint implies finiteness
of the first term. -/
theorem finiteKernel {L : D ⥤ C} (a : L ⊣ F) : FiniteAbelianCategory k B := by
  let := s.full
  obtain ⟨P,⟨t⟩⟩ := (s.kernel _).mpr (s.normal.trivial_left k a)
  let u := a.homEquiv _ _ t.inv
  have bij (X : B) : Function.Bijective (fun f : P ⟶ X => u ≫ F.map (i.map f)) := by
    let e : (P ⟶ X) ≃ (𝟙_ D ⟶ F.obj (i.obj X)) :=
      (Functor.FullyFaithful.ofFullyFaithful i).homEquiv.trans <|
        t.homFromEquiv.trans (a.homEquiv _ _)
    have eq : (fun f : P ⟶ X => u ≫ F.map (i.map f)) = e := by
      funext f
      exact (a.homEquiv_naturality_right t.inv (i.map f)).symm
    rw [eq]
    exact e.bijective
  obtain ⟨p,sep⟩ := s.projectiveSeparator k u bij
  exact FiniteAbelianCategory.ofProjectiveSeparator k P sep

end TensorExactSequence
end CatLib
