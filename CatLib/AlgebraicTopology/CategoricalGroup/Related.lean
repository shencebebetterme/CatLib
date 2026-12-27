/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:31:11 +08:00
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.Cylinder
public import CatLib.AlgebraicTopology.CategoricalGroup.FundamentalGroup
public import CatLib.AlgebraicTopology.CategoricalGroup.Vertical
public import CatLib.AlgebraicTopology.Realization.RelativeCylinder

@[expose] public section

/-!
# Comparing diagrams through a cylinder

Allowing the arrow over a distinguished object to carry any label isomorphic to the
unit lets us change the vertex of a diagram. If the two vertices already coincide,
the fundamental group calculation contracts this arrow relative to its endpoints.
-/

noncomputable section

namespace CatLib.CategoricalGroup.Pentagon

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open SSet.modelCategoryQuillen

universe v u w b c t r

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {A : Type w} [CommGroup A] {S : Products.{v,u,w,b,c} C A} {D : Pentagon S}

/-- A loop carrying a label isomorphic to the unit bounds a triangle with two
degenerate sides. -/
theorem exists_triangle_of_unit_edge {e : D.nerve _⦋1⦌} {v : D.nerve _⦋0⦌}
    (h₁ : D.nerve.δ 1 e = v) (h₀ : D.nerve.δ 0 e = v)
    (hu : Nonempty ((show D.Simplex (Fin 2) from e).edge 0 1 (by decide) ≅ 𝟙_ C)) :
    ∃ z : D.nerve _⦋2⦌, D.nerve.δ 2 z = e ∧
      D.nerve.δ 0 z = D.nerve.σ 0 v ∧ D.nerve.δ 1 z = D.nerve.σ 0 v := by
  have hs : SSet.IsSphere (X := D.nerve) (n := 0) v e := by
    intro i
    have hv : constSimplex (X := D.nerve) v 0 = v := by
      have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
      simp [constSimplex, h]
    rw [hv]
    fin_cases i
    · exact h₀
    · exact h₁
  obtain ⟨z, hz, hd⟩ := exists_face_eq_of_edgeValue_eq_one (D := D) hs
    (toSkeleton_eq_toSkeleton_iff.mpr hu)
  have h : Simplex.const (D := D) v (Fin 2) = D.nerve.σ 0 v :=
    congrArg (fun f : Fin 2 →o Fin 1 => (show D.Simplex (Fin 1) from v).pullback D f)
      (OrderHom.ext _ _ (Subsingleton.elim _ _))
  exact ⟨z, hz, (hd 0 (by decide)).trans h, (hd 1 (by decide)).trans h⟩

namespace Diagram

/-- A comparison of diagrams by a cylinder with a unit label over the chosen object. -/
def Related {J : Type t} [Category.{r} J] (j : J) (x y : D.Diagram J) : Prop :=
  ∃ z : D.Diagram (J × Fin 2), z.comap (Prod.sectL J 0) = x ∧
    z.comap (Prod.sectL J 1) = y ∧ Nonempty (z.obj ((Prod.interval J).app j) ≅ 𝟙_ C)

variable {J : Type} [Category.{max u b c} J]

/-- In a simplicial homotopy the label of the vertical edge is the label of the
interval arrow in the corresponding diagram. -/
theorem related_iff_exists_homotopy_along (j : J) (φ₀ φ₁ : CategoryTheory.nerve J ⟶ D.nerve) :
    Related j (ofMap φ₀) (ofMap φ₁) ↔
      ∃ K : CategoryTheory.nerve J ⊗ Δ[1] ⟶ D.nerve, ι₀ ≫ K = φ₀ ∧ ι₁ ≫ K = φ₁ ∧
        Nonempty ((show D.Simplex (Fin 2) from K.app (op ⦋1⦌)
          (verticalEdge (B := CategoryTheory.nerve J) (ComposableArrows.mk₀ j))).edge
            0 1 (by decide) ≅ 𝟙_ C) := by
  have edge (z : D.Diagram (J × Fin 2)) :
      (show D.Simplex (Fin 2) from (nerve.ofCylinder J ≫ z.toMap).app (op ⦋1⦌)
        (verticalEdge (B := CategoryTheory.nerve J) (ComposableArrows.mk₀ j))).edge
          0 1 (by decide) = z.obj ((Prod.interval J).app j) := rfl
  constructor
  · rintro ⟨z, h₀, h₁, hu⟩
    refine ⟨nerve.ofCylinder J ≫ z.toMap, ?_, ?_, by rw [edge]; exact hu⟩
    · change (z.comap (Prod.sectL J 0)).toMap = φ₀
      rw [h₀, toMap_ofMap]
    · change (z.comap (Prod.sectL J 1)).toMap = φ₁
      rw [h₁, toMap_ofMap]
  · rintro ⟨K, h₀, h₁, hu⟩
    let z := ofMap (nerve.toCylinder J ≫ K)
    have hz : nerve.ofCylinder J ≫ z.toMap = K := by
      rw [show z.toMap = _ from toMap_ofMap (nerve.toCylinder J ≫ K)]
      exact (nerve.cylinderIso J).inv_hom_id_assoc K
    refine ⟨z, ?_, ?_, by rw [← edge, hz]; exact hu⟩
    · have h : (z.comap (Prod.sectL J 0)).toMap = φ₀ := by
        rw [← h₀, ← hz]
        rfl
      rw [← h, ofMap_toMap]
    · have h : (z.comap (Prod.sectL J 1)).toMap = φ₁ := by
        rw [← h₁, ← hz]
        rfl
      rw [← h, ofMap_toMap]

/-- If the endpoints agree over the chosen object, a comparison is equivalent to a
homotopy keeping that object fixed throughout. -/
theorem related_iff_exists_homotopy (j : J) (φ₀ φ₁ : CategoryTheory.nerve J ⟶ D.nerve)
    (h : φ₀.app (op ⦋0⦌) (ComposableArrows.mk₀ j) = φ₁.app (op ⦋0⦌) (ComposableArrows.mk₀ j)) :
    Related j (ofMap φ₀) (ofMap φ₁) ↔
      ∃ K : CategoryTheory.nerve J ⊗ Δ[1] ⟶ D.nerve, ι₀ ≫ K = φ₀ ∧ ι₁ ≫ K = φ₁ ∧
        (Subcomplex.ofSimplex (X := CategoryTheory.nerve J) (n := 0) (ComposableArrows.mk₀ j)).ι
          ▷ Δ[1] ≫ K = fst _ _ ≫ (Subcomplex.ofSimplex (X := CategoryTheory.nerve J)
            (n := 0) (ComposableArrows.mk₀ j)).ι ≫ φ₀ := by
  have := D.kanComplex
  constructor
  · intro hr
    obtain ⟨K, h₀, h₁, hu⟩ := (related_iff_exists_homotopy_along j φ₀ φ₁).mp hr
    let i : CategoryTheory.nerve J _⦋0⦌ := ComposableArrows.mk₀ j
    have hi : D.nerve.δ 1 (K.app _ (verticalEdge i)) = φ₀.app _ i := by
      rw [← h₀]
      refine (ConcreteCategory.congr_hom (K.naturality (SimplexCategory.δ 1).op)
        (verticalEdge i)).symm.trans (congrArg (K.app (op ⦋0⦌)) (Prod.ext ?_ ?_))
      · exact ConcreteCategory.congr_hom ((CategoryTheory.nerve J).δ_comp_σ_succ (i := 0)) i
      · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun k => by fin_cases k; rfl)))
    obtain ⟨z, h₂, h₀z, h₁z⟩ := exists_triangle_of_unit_edge (D := D) hi
      (by rw [δ_zero_verticalEdge, h₁]; exact h.symm) hu
    exact exists_based_homotopy_of_triangle h₀ h₁ i z h₂
      (h₀z.trans (congrArg (D.nerve.σ 0) h)) h₁z
  · intro hk
    obtain ⟨z, h₀, h₁, hv⟩ := (exists_homotopy_iff φ₀ φ₁ j).mp hk
    refine ⟨z, by rw [← h₀, ofMap_toMap], by rw [← h₁, ofMap_toMap], ?_⟩
    have e : z.obj ((Prod.interval J).app j) = (ofMap φ₀).obj (𝟙 j) := by
      have h' := Simplex.edge_congr (hv (𝟭 (Fin 2))) (i := 0) (j := 1) (by decide)
      exact h'.trans (edge_eq φ₀ ((Functor.const (Fin 2)).obj j) (by decide))
    rw [e]
    exact ⟨(ofMap φ₀).identityIso j⟩

/-- Move the vertex over the chosen object to any vertex, along an edge labelled
by the unit. -/
theorem exists_related (j : J) (x : D.Diagram J) (z : D.nerve _⦋0⦌) :
    ∃ y : D.Diagram J, y.toMap.app (op ⦋0⦌) (ComposableArrows.mk₀ j) = z ∧ Related j x y := by
  have := D.kanComplex
  let i : CategoryTheory.nerve J _⦋0⦌ := ComposableArrows.mk₀ j
  obtain ⟨e, h₁, h₀, he⟩ := exists_edge_δ_eq (D := D) (x.toMap.app _ i) z (𝟙_ C)
  obtain ⟨K, hK, hKe⟩ := exists_homotopy_along x.toMap i e h₁
  refine ⟨ofMap (ι₁ ≫ K), ?_, ?_⟩
  · rw [toMap_ofMap]
    exact (δ_zero_verticalEdge K i).symm.trans ((congrArg (D.nerve.δ 0) hKe).trans h₀)
  · rw [← ofMap_toMap x, related_iff_exists_homotopy_along]
    exact ⟨K, hK, rfl, by rw [hKe, he]; exact ⟨Iso.refl _⟩⟩

end Diagram
end CatLib.CategoricalGroup.Pentagon

end
