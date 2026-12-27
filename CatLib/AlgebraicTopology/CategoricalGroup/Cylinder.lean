/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.DiagramEquiv
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Products.Basic

@[expose] public section

/-! # The cylinder on the nerve of a category

A homotopy keeping a vertex fixed is equivalently a diagram indexed by
the product category whose restriction to the corresponding interval is
constant.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet

universe v'

namespace CategoryTheory.nerve

variable (J : Type) [Category.{v'} J]

/-- A simplex of the nerve of `J × Fin 2` as a simplex of the cylinder. -/
def toCylinder : nerve (J × Fin 2) ⟶ nerve J ⊗ Δ[1] where
  app n := ↾fun τ => (τ ⋙ CategoryTheory.Prod.fst J (Fin 2),
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun i => (τ.obj i).2, fun _ _ h => leOfHom (τ.map (homOfLE h)).2⟩))
  naturality _ _ f := by
    ext τ
    rfl

/-- A simplex of the cylinder as a simplex of the nerve of `J × Fin 2`. -/
def ofCylinder : nerve J ⊗ Δ[1] ⟶ nerve (J × Fin 2) where
  app n := ↾fun x => Functor.prod' x.1 (stdSimplex.asOrderHom x.2).monotone.functor
  naturality _ _ f := by
    ext x
    rfl


/-- The cylinder is itself the nerve of the product category. -/
def cylinderIso : nerve (J × Fin 2) ≅ nerve J ⊗ Δ[1] where
  hom := toCylinder J
  inv := ofCylinder J
  hom_inv_id := by ext n σ; rfl
  inv_hom_id := by
    ext n σ
    · rfl
    · apply stdSimplex.objEquiv.injective
      ext i
      rfl

end CategoryTheory.nerve

noncomputable section
namespace CatLib.CategoricalGroup
open CategoryTheory MonoidalCategory

universe v u w b c

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {A : Type w} [CommGroup A]
variable {S : Products.{v,u,w,b,c} C A}
  {D : Pentagon S}
  {ι κ : Type} [LinearOrder ι] [LinearOrder κ]

open Simplicial Opposite

namespace Pentagon

namespace Diagram
variable {J : Type} [Category.{max u b c} J]

/-- The value of a simplicial map on a constant chain is degenerate. -/
theorem value_const (φ : CategoryTheory.nerve J ⟶ D.nerve) (j : J) {n : ℕ} :
    value φ (n := n) ((Functor.const _).obj j) =
      (value φ (ComposableArrows.mk₀ j)).pullback _ (OrderHom.const _ (0 : Fin 1)) :=
  value_comp_monotone φ (ComposableArrows.mk₀ j) (OrderHom.const _ (0 : Fin 1))

/-- A homotopy constant on the line over an object is data on the cylinder with the given ends
whose restriction to that line is constant. -/
theorem exists_homotopy_iff (φ₀ φ₁ : CategoryTheory.nerve J ⟶ D.nerve) (j : J) :
    (∃ K : CategoryTheory.nerve J ⊗ Δ[1] ⟶ D.nerve, ι₀ ≫ K = φ₀ ∧ ι₁ ≫ K = φ₁ ∧
      (Subcomplex.ofSimplex (X := CategoryTheory.nerve J) (n := 0) (ComposableArrows.mk₀ j)).ι ▷ Δ[1] ≫ K =
        fst _ _ ≫ (Subcomplex.ofSimplex (X := CategoryTheory.nerve J) (n := 0) (ComposableArrows.mk₀ j)).ι ≫
          φ₀) ↔
    ∃ x : D.Diagram (J × Fin 2), (x.comap (Prod.sectL J 0)).toMap = φ₀ ∧
      (x.comap (Prod.sectL J 1)).toMap = φ₁ ∧
        ∀ {n : ℕ} (τ : ComposableArrows (Fin 2) n),
          (x.comap (Prod.sectR j (Fin 2))).simplex τ = value φ₀ ((Functor.const _).obj j) := by
  constructor
  · rintro ⟨K, h₀, h₁, h₂⟩
    have hD := toMap_ofMap (nerve.toCylinder J ≫ K)
    refine ⟨ofMap (nerve.toCylinder J ≫ K), ?_, ?_, fun {n} τ => ?_⟩
    · ext n σ
      refine (ConcreteCategory.congr_hom (congr_app hD n) (σ ⋙ Prod.sectL J 0)).trans ?_
      exact ConcreteCategory.congr_hom (congr_app h₀ n) σ
    · ext n σ
      refine (ConcreteCategory.congr_hom (congr_app hD n) (σ ⋙ Prod.sectL J 1)).trans ?_
      exact ConcreteCategory.congr_hom (congr_app h₁ n) σ
    · refine (ConcreteCategory.congr_hom (congr_app hD (op ⦋n⦌))
        (τ ⋙ Prod.sectR j (Fin 2))).trans ?_
      let x : ((Subcomplex.ofSimplex (X := CategoryTheory.nerve J) (n := 0) (ComposableArrows.mk₀ j)) :
          SSet).obj (op ⦋n⦌) := ⟨(Functor.const _).obj j,
        (Subcomplex.mem_ofSimplex_obj_iff (X := CategoryTheory.nerve J) _ _).2
          ⟨SimplexCategory.const _ _ 0, rfl⟩⟩
      exact ConcreteCategory.congr_hom (congr_app h₂ (op ⦋n⦌))
        ((x, stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
          ⟨τ.obj, fun _ _ h => leOfHom (τ.map (homOfLE h))⟩)) : _ × _)
  · rintro ⟨D, h₀, h₁, h₂⟩
    refine ⟨nerve.ofCylinder J ≫ D.toMap, ?_, ?_, ?_⟩
    · rw [← h₀]
      ext n σ
      rfl
    · rw [← h₁]
      ext n σ
      rfl
    · ext n ⟨⟨x, hx⟩, s⟩
      obtain ⟨f, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hx
      exact h₂ (stdSimplex.asOrderHom s).monotone.functor

end Diagram

end Pentagon
end CatLib.CategoricalGroup
