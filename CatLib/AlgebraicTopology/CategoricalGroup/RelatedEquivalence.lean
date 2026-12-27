/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:33:05 +08:00
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.Related

@[expose] public section

/-!
# Equivalence of diagrams by cylinders

For two homotopies with common source, Kan filling compares the endpoints and
records a triangle on the vertical edges. Its multiplication law preserves the
unit condition, even when the intermediate diagram has a different vertex.
-/

noncomputable section

open CategoryTheory MonoidalCategory Simplicial Opposite SSet
open SSet.modelCategoryQuillen

universe v u w b c t r

namespace SSet

open Limits HomotopicalAlgebra

/-- Two homotopies with the same start give a homotopy between their ends, together
with the corresponding triangle over a chosen vertex. -/
theorem exists_homotopy_ends_with_triangle {X Y : SSet.{u}} [KanComplex Y] (i : X _⦋0⦌)
    {H K : X ⊗ Δ[1] ⟶ Y} (h : ι₀ ≫ H = ι₀ ≫ K) :
    ∃ L : X ⊗ Δ[1] ⟶ Y, ι₀ ≫ L = ι₁ ≫ H ∧ ι₁ ≫ L = ι₁ ≫ K ∧
      ∃ z : Y _⦋2⦌, Y.δ 2 z = H.app _ (verticalEdge i) ∧
        Y.δ 1 z = K.app _ (verticalEdge i) ∧ Y.δ 0 z = L.app _ (verticalEdge i) := by
  obtain ⟨G, h₀₁, h₀₂⟩ := (isPushout_whiskerLeft horn₂₀.isPushout X).exists_desc H K
    (by rw [whiskerLeft_δ_one_eq, Category.assoc, Category.assoc, h])
  have sq : CommSq G (X ◁ Λ[2, 0].ι) (terminal.from Y) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  have := ((anodyneExtensions.horn_ι (0 : Fin 3)).whiskerLeft X) _
    (mem_fibrations (terminal.from Y))
  let F := sq.lift
  have h₂ : X ◁ stdSimplex.δ 2 ≫ F = H := by
    rw [← h₀₁, ← sq.fac_left, ← whiskerLeft_comp_assoc, horn.ι_ι]
  have h₁ : X ◁ stdSimplex.δ 1 ≫ F = K := by
    rw [← h₀₂, ← sq.fac_left, ← whiskerLeft_comp_assoc, horn.ι_ι]
  refine ⟨X ◁ stdSimplex.δ 0 ≫ F, ?_, ?_, ?_⟩
  · rw [← h₂]
    simp only [← Category.assoc, ι₀_whiskerLeft_δ, ι₁_whiskerLeft_δ]
    rfl
  · rw [← h₁]
    simp only [← Category.assoc, ι₁_whiskerLeft_δ]
    rfl
  · let v : (X ⊗ Δ[2] : SSet.{u}) _⦋2⦌ := (constSimplex i 2, stdSimplex.objEquiv.symm (𝟙 _))
    have hv (k : Fin 3) : Y.δ k (F.app _ v) =
        (X ◁ stdSimplex.δ k ≫ F).app _ (verticalEdge i) := by
      refine (ConcreteCategory.congr_hom (F.naturality (SimplexCategory.δ k).op) v).symm.trans
        (congrArg (F.app (op ⦋1⦌)) (Prod.ext ?_ ?_))
      · change X.δ k (constSimplex i 2) = X.σ 0 i
        rw [δ_constSimplex]
        exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => X.map f.op i) (Subsingleton.elim _ _)
      · exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun _ => rfl)))
    exact ⟨F.app _ v, by rw [hv, h₂], by rw [hv, h₁], hv 0⟩

end SSet

namespace CatLib.CategoricalGroup.Pentagon.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {A : Type w} [CommGroup A] {S : Products.{v,u,w,b,c} C A} {D : Pentagon S}

@[refl]
theorem Related.refl {J : Type t} [Category.{r} J] (j : J) (x : D.Diagram J) :
    Related j x x :=
  ⟨x.comap (CategoryTheory.Prod.fst J (Fin 2)), rfl, rfl, ⟨x.identityIso j⟩⟩

variable {J : Type} [Category.{max u b c} J] {j : J} {x y z : D.Diagram J}

/-- If two comparisons have the same source, their targets are related. -/
theorem Related.of_common_source (h : Related j x y) (k : Related j x z) : Related j y z := by
  have := D.kanComplex
  rw [← ofMap_toMap x, ← ofMap_toMap y, related_iff_exists_homotopy_along] at h
  rw [← ofMap_toMap x, ← ofMap_toMap z, related_iff_exists_homotopy_along] at k
  obtain ⟨H, h₀, h₁, hu⟩ := h
  obtain ⟨K, k₀, k₁, ku⟩ := k
  let i : CategoryTheory.nerve J _⦋0⦌ := ComposableArrows.mk₀ j
  obtain ⟨L, l₀, l₁, σ, a, b, c⟩ := exists_homotopy_ends_with_triangle i (h₀.trans k₀.symm)
  rw [← ofMap_toMap y, ← ofMap_toMap z, related_iff_exists_homotopy_along]
  refine ⟨L, l₀.trans h₁, l₁.trans k₁, ?_⟩
  have e : edgeValue (D := D) (D.nerve.δ 2 σ) * edgeValue (D := D) (D.nerve.δ 0 σ) =
      edgeValue (D := D) (D.nerve.δ 1 σ) := edgeValue_mul (D := D) σ
  rw [a, b, c] at e
  have p : edgeValue (D := D) (H.app _ (verticalEdge i)) = 1 :=
    toSkeleton_eq_toSkeleton_iff.mpr hu
  have q : edgeValue (D := D) (K.app _ (verticalEdge i)) = 1 :=
    toSkeleton_eq_toSkeleton_iff.mpr ku
  rw [p, q, one_mul] at e
  exact toSkeleton_eq_toSkeleton_iff.mp e

@[symm]
theorem Related.symm (h : Related j x y) : Related j y x :=
  h.of_common_source (.refl j x)

@[trans]
theorem Related.trans (h : Related j x y) (k : Related j y z) : Related j x z :=
  h.symm.of_common_source k

theorem related_equivalence (j : J) : Equivalence (Related (D := D) j) :=
  ⟨Related.refl j, Related.symm, Related.trans⟩

end CatLib.CategoricalGroup.Pentagon.Diagram

end
