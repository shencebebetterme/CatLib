/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:35:42 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneProjective
public import Mathlib.RingTheory.Flat.Basic

/-! # The Hom formula for Deligne products (EGNO 1.11.2)

The projective-pair calculation extends first in one source variable and
then in the other. An epimorphism from a projective detects equality and a
projective presentation detects which morphisms descend. Flatness of vector
spaces keeps the resulting kernel calculation exact after tensoring.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits Opposite
open scoped CategoryTheory.Prod TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u v w t l
variable {k : Type l} [Field k]
    {C : Type u} {D : Type w} {E : Type t} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [Abelian C] [Abelian D] [Abelian E] [Linear k C] [Linear k D] [Linear k E]

namespace DeligneTensorProduct

variable (T : DeligneTensorProduct.{v,max (v+1) l} k C D E)
local notation "J" => ObjectProperty.FullSubcategory.obj (DeligneTensorProduct.tensor T)


section Descent

variable [EnoughProjectives C]

/-- A natural map from `Hom(-, X) ⊗ V` to `Hom(F(-), Z)` that is bijective
on projectives is bijective everywhere, provided `F` is right exact. -/
theorem bijective_of_projectives (F : C ⥤ E) [PreservesFiniteColimits F]
    [F.PreservesZeroMorphisms] (X : C) (Z : E) (V : Type v) [AddCommGroup V] [Module k V]
    (φ : ∀ P : C, ((P ⟶ X) ⊗[k] V) →ₗ[k] (F.obj P ⟶ Z))
    (nat : ∀ (P Q : C) (f : P ⟶ Q) (g : Q ⟶ X) (z : V),
      φ P ((f ≫ g) ⊗ₜ[k] z) = F.map f ≫ φ Q (g ⊗ₜ[k] z))
    (bij : ∀ P : C, [Projective P] → Function.Bijective (φ P)) (P : C) :
    Function.Bijective (φ P) := by
  have comm {U W : C} (f : U ⟶ W) (x : (W ⟶ X) ⊗[k] V) :
      φ U ((Linear.leftComp k X f).rTensor V x) = F.map f ≫ φ W x := by
    induction x with
    | tmul g z => exact nat U W f g z
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, Preadditive.comp_add]
  let p := Projective.π P
  let q := Projective.π (kernel p)
  let r := q ≫ kernel.ι p
  have inj : Function.Injective (Linear.leftComp k X p) := fun _ _ h => (cancel_epi p).mp h
  have seq : Function.Exact (Linear.leftComp k X p) (Linear.leftComp k X r) := by
    intro g
    change r ≫ g = 0 ↔ ∃ a : P ⟶ X, p ≫ a = g
    constructor
    · intro hg
      have hz : kernel.ι p ≫ g = 0 :=
        (cancel_epi q).mp (by rw [← Category.assoc, comp_zero]; exact hg)
      exact ⟨Abelian.epiDesc p g hz, Abelian.comp_epiDesc p g hz⟩
    · rintro ⟨a, rfl⟩
      simp [r]
  constructor
  · intro x y eq
    apply Module.Flat.rTensor_preserves_injective_linearMap (M := V) _ inj
    apply (bij _).injective
    rw [comm, comm, eq]
  · intro f
    obtain ⟨z, hz⟩ := (bij _).surjective (F.map p ≫ f)
    have hz' : (Linear.leftComp k X r).rTensor V z = 0 := by
      apply (bij _).injective
      rw [comm, hz, ← Category.assoc, ← F.map_comp, map_zero]
      simp [r]
    obtain ⟨y, hy⟩ := (Module.Flat.rTensor_exact V seq z).mp hz'
    refine ⟨y, (cancel_epi (F.map p)).mp ?_⟩
    rw [← comm, hy, hz]

end Descent

variable [EnoughProjectives C] [EnoughProjectives D] [EnoughProjectives E]

omit [EnoughProjectives D] in
/-- Descent in the first source variable only. -/
theorem mapTensor_bijective_left (P X : C) (Q Y : D) [Projective Q] :
    Function.Bijective (T.tensor.mapTensor P X Q Y) := by
  let F := Prod.sectL C Q ⋙ J
  let : PreservesFiniteColimits F := (T.tensor.property.1 Q).1
  let : F.Additive := T.tensor.additiveLeft Q
  refine bijective_of_projectives F X ((J).obj (X, Y)) (Q ⟶ Y)
    (fun A => T.tensor.mapTensor A X Q Y) ?_ (fun A _ => T.mapTensor_bijective_of_projective A Q X Y) P
  intro A B f g z
  change T.tensor.mapTensor A X Q Y ((f ≫ g) ⊗ₜ[k] z) =
    (J).map (f ×ₘ 𝟙 Q) ≫ T.tensor.mapTensor B X Q Y (g ⊗ₜ[k] z)
  rw [RightExactBilinearFunctor.mapTensor_tmul, RightExactBilinearFunctor.mapTensor_tmul,
    ← (J).map_comp]
  simp

/-- The canonical map on tensor products of Hom spaces is bijective. -/
theorem mapTensor_bijective (P X : C) (Q Y : D) :
    Function.Bijective (T.tensor.mapTensor P X Q Y) := by
  let F := Prod.sectR P D ⋙ J
  let : PreservesFiniteColimits F := (T.tensor.property.2 P).1
  let : F.Additive := T.tensor.additiveRight P
  let φ (A : D) := (T.tensor.mapTensor P X A Y).comp
    (TensorProduct.comm k (A ⟶ Y) (P ⟶ X)).toLinearMap
  have bij : Function.Bijective (φ Q) := by
    refine bijective_of_projectives F Y ((J).obj (X, Y)) (P ⟶ X) φ ?_ (fun A _ =>
      (T.mapTensor_bijective_left P X A Y).comp (TensorProduct.comm k _ _).bijective) Q
    intro A B f g z
    change T.tensor.mapTensor P X A Y (z ⊗ₜ[k] (f ≫ g)) =
      (J).map (𝟙 P ×ₘ f) ≫ T.tensor.mapTensor P X B Y (z ⊗ₜ[k] g)
    rw [RightExactBilinearFunctor.mapTensor_tmul, RightExactBilinearFunctor.mapTensor_tmul,
      ← (J).map_comp]
    simp
  have eq : ⇑(T.tensor.mapTensor P X Q Y) =
      (φ Q) ∘ (TensorProduct.comm k (Q ⟶ Y) (P ⟶ X)).symm := by
    funext x
    simp [φ]
  rw [eq]
  exact bij.comp (TensorProduct.comm k _ _).symm.bijective

/-- EGNO 1.11.2. The exterior product identifies Hom spaces on pure
objects with tensor products of Hom spaces. -/
def homEquiv (P X : C) (Q Y : D) :
    ((P ⟶ X) ⊗[k] (Q ⟶ Y)) ≃ₗ[k] ((J).obj (P, Q) ⟶ (J).obj (X, Y)) :=
  LinearEquiv.ofBijective _ (T.mapTensor_bijective P X Q Y)

/-- The Hom equivalence takes a pure tensor to the exterior product of arrows. -/
@[simp] theorem homEquiv_tmul {P X : C} {Q Y : D} (f : P ⟶ X) (g : Q ⟶ Y) :
    T.homEquiv P X Q Y (f ⊗ₜ[k] g) = (J).map (f ×ₘ g) :=
  T.tensor.mapTensor_tmul f g

end DeligneTensorProduct
end CatLib
