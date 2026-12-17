/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:41:45 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneExteriorHom
public import CatLib.CategoryTheory.Semisimple.Closure
public import CatLib.TensorCategory.Center.Factorizable
public import CatLib.Modular.MugerNondegeneracy
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Transparent objects of a factorizable tensor category

Shimizu, *Non-degeneracy conditions for braided finite tensor categories*,
Theorem 1.1, factorizability implies triviality of the Müger center.
In the absence of semisimplicity one must rule out nonsplit extensions
of the tensor unit. The exterior Hom formula does this for all objects
by testing maps out of a transparent object against maps from the unit.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
open scoped Classical CategoryTheory.Prod TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe u

namespace DeligneTensorProduct
variable {k : Type u} [Field k] {C P : Type*} [Category.{u} C] [Category.{u} P]
    [Abelian C] [Abelian P] [Linear k C] [Linear k P]
    (T : DeligneTensorProduct.{u,u+1} k C C P)
    {X U : C} [Simple U]

/-- If `X ⊠ U ≅ U ⊠ X`, the maps from `U` to `X` are jointly epic. -/
theorem jointlyEpic_of_swap
    (e : T.tensor.obj.obj (X,U) ≅ T.tensor.obj.obj (U,X))
    {Y : C} (f : X ⟶ Y) (h : ∀ g : U ⟶ X, g ≫ f = 0) : f = 0 := by
  have zero (x : (U ⟶ X) ⊗[k] (X ⟶ U)) :
      T.exteriorHomEquiv U X X U x ≫ T.tensor.obj.map (f ×ₘ 𝟙 U) = 0 := by
    induction x with
    | add x y hx hy => rw [map_add, Preadditive.add_comp, hx, hy, add_zero]
    | tmul g a =>
      rw [T.exteriorHomEquiv_tmul, ← Functor.map_comp]
      change T.tensor.obj.map ((g ≫ f) ×ₘ (a ≫ 𝟙 U)) = 0
      rw [h, ← T.exteriorHomEquiv_tmul, TensorProduct.zero_tmul, map_zero]
  obtain ⟨x,hx⟩ := (T.exteriorHomEquiv U X X U).surjective e.inv
  have z : f ⊗ₜ[k] 𝟙 U = 0 := by
    apply (T.exteriorHomEquiv X Y U U).injective
    rw [map_zero, T.exteriorHomEquiv_tmul]
    apply (cancel_epi e.inv).mp
    rw [comp_zero, ← hx]
    exact zero x
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one k (id_nonzero U)
  simpa [hl] using congrArg (fun a =>
    TensorProduct.rid k (X ⟶ Y) (TensorProduct.map LinearMap.id l a)) z

/-- In a locally finite category, moving a simple object `U` across `X` in
the exterior product forces `X` to be a finite direct sum of copies of `U`. -/
theorem sum_of_swap [LocallyFinite k C]
    (e : T.tensor.obj.obj (X,U) ≅ T.tensor.obj.obj (U,X)) :
    ∃ n : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin n => U) := by
  let b := Module.finBasis k (U ⟶ X)
  have : Epi (biproduct.desc b) := by
    apply Preadditive.epi_of_cancel_zero
    intro Y f z
    apply T.jointlyEpic_of_swap e f
    intro a
    have entry (j) : b j ≫ f = 0 := by
      simpa [← Category.assoc] using congrArg (biproduct.ι (fun _ => U) j ≫ ·) z
    rw [← b.sum_repr a, Preadditive.sum_comp]
    simp [Linear.smul_comp, entry]
  have sem := IsFiniteSemisimple.of_simples
    (fun _ : Fin (Module.finrank k (U ⟶ X)) => U) (fun _ => inferInstance)
  obtain ⟨n,V,s,⟨d⟩⟩ := (sem.quotient (biproduct.desc b)
    (LocallyFinite.finite_length (k := k) X)).1
  have iso (j : Fin n) : Nonempty (V j ≅ U) := by
    let := s j
    have nz : ∃ g : U ⟶ X, g ≫ d.hom ≫ biproduct.π V j ≠ 0 := by
      by_contra! h
      have hz := T.jointlyEpic_of_swap e (d.hom ≫ biproduct.π V j) h
      exact id_nonzero (V j) (by
        simpa using congrArg (fun a => biproduct.ι V j ≫ d.inv ≫ a) hz)
    obtain ⟨g, hg⟩ := nz
    let := isIso_of_hom_simple hg
    exact ⟨(asIso (g ≫ d.hom ≫ biproduct.π V j)).symm⟩
  exact ⟨n, ⟨d ≪≫ biproduct.mapIso (fun j => (iso j).some)⟩⟩

end DeligneTensorProduct

namespace FusionCenter
variable (k : Type u) [Field k] (C : Type (u+1)) [Category.{u} C] [TensorCategory k C]
    [BraidedCategory C] {P : Type (u+1)} [Category.{u} P] [Abelian P] [Linear k P]
    (T : DeligneTensorProduct.{u,u+1} k C C P)

/-- Full faithfulness of the canonical center functor already forces every
transparent object to split as a sum of units. -/
theorem trivialMuger_of_fullyFaithful (ff : (centerLift k C T).FullyFaithful) :
    IsMugerNondegenerate C := by
  let : Simple (𝟙_ C) := RingCategory.simpleUnit k
  funext X
  apply propext
  constructor
  · intro h
    let between : (Center.ofBraided C).obj X ≅ (reverseBraided (A := C)).obj X :=
      (RelativeCenter.equivIdentity C).fullyFaithfulFunctor.preimageIso
        (RelativeCenter.sectionIso (𝟭 C) X (fun U => h U trivial))
    exact T.sum_of_swap (ff.preimageIso ((centerLiftPositive k C T).app X ≪≫ between ≪≫
      ((centerLiftNegative k C T).app X).symm))
  · rintro ⟨n, ⟨e⟩⟩ Y _
    exact ((Centralizes.biproduct_right (fun _ : Fin n => 𝟙_ C)
      (fun _ => (Centralizes.unit_left Y).symm)).of_mono_right e.hom).symm

/-- Shimizu, Theorem 1.1. A factorizable braided tensor category
has trivial Müger center. No semisimplicity assumption is needed. -/
theorem trivialMuger_of_factorizable (h : IsFactorizable k C T) : IsMugerNondegenerate C := by
  let : (centerLift k C T).IsEquivalence := h
  exact trivialMuger_of_fullyFaithful k C T (centerLift k C T).asEquivalence.fullyFaithfulFunctor

end FusionCenter
end CatLib
