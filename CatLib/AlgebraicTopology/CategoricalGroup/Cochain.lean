/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.Second

@[expose] public section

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


/-- Data with the same objects and products differ by scalars. -/
theorem PreSimplex.exists_eq_rescale {ι : Type} [LinearOrder ι] {x y : PreSimplex S ι}
    (h : x.toSimplexFrame = y.toSimplexFrame) : ∃ β, y = x.rescale β := by
  obtain ⟨F, a⟩ := x
  obtain ⟨F', a'⟩ := y
  obtain rfl : F = F' := h
  have H : ∀ i j l m : ι, ∃ z : A, ∀ (p : i ≤ j) (q : j ≤ l) (r : l ≤ m),
      a' p q r = S.act z (a p q r) := fun i j l m => by
    by_cases h : i ≤ j ∧ j ≤ l ∧ l ≤ m
    · obtain ⟨z, hz, -⟩ := S.act_transitive (a h.1 h.2.1 h.2.2) (a' h.1 h.2.1 h.2.2)
      exact ⟨z, fun _ _ _ => hz.symm⟩
    · exact ⟨1, fun p q r => absurd ⟨p, q, r⟩ h⟩
  choose β hβ using H
  exact ⟨β, PreSimplex.ext' rfl fun p q r => heq_of_eq (hβ _ _ _ _ p q r)⟩

namespace PreSimplex

variable (x : PreSimplex S ι)

theorem rescale_one : x.rescale (fun _ _ _ _ => 1) = x :=
  PreSimplex.ext' rfl fun _ _ _ => heq_of_eq (S.act_one _)

theorem rescale_apply {β γ : ι → ι → ι → ι → A} (h : x.rescale β = x.rescale γ)
    {i j l m : ι} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) : β i j l m = γ i j l m := by
  have h' : S.act (β i j l m) (x.tetrahedron p q r) =
      S.act (γ i j l m) (x.tetrahedron p q r) :=
    eq_of_heq (show HEq ((x.rescale β).tetrahedron p q r) ((x.rescale γ).tetrahedron p q r)
      from by rw [h])
  exact (S.act_transitive _ _).unique h' rfl

theorem rescale_comp (β γ : ι → ι → ι → ι → A) :
    (x.rescale β).rescale γ = x.rescale (fun i j l m => γ i j l m * β i j l m) :=
  PreSimplex.ext' rfl fun _ _ _ => heq_of_eq (S.act_mul _ _ _).symm

end PreSimplex

namespace Pentagon

variable {v : D.Simplex (Fin 1)}

/-- All products of a 3-sphere are those of its base vertex. -/
theorem Simplex.IsSphere.frame_eq {x : D.Simplex (Fin 4)} (hx : x.IsSphere v) :
    x.toFrame = (Simplex.const v _).toFrame := by
  refine SimplexFrame.ext' (funext fun i => funext fun j => funext fun p => ?_)
    fun {i j l} p q => ?_
  · obtain ⟨u, i', j', -, rfl, rfl, -⟩ := exists_lifts_tetrahedron i j j
    exact Simplex.edge_congr (hx u) (Fin.succAbove_le_succAbove_iff.1 p)
  · obtain ⟨u, i', j', l', rfl, rfl, rfl⟩ := exists_lifts_tetrahedron i j l
    exact PartialSimplex.heq_triangle (hx u) (Fin.succAbove_le_succAbove_iff.1 p)
      (Fin.succAbove_le_succAbove_iff.1 q)

/-- The unique value of the 3-cochain on the nondegenerate tetrahedron. -/
def tetrahedronValue {x : D.Simplex (Fin 4)} (hx : x.IsSphere v) : A :=
  (PreSimplex.exists_eq_rescale (Simplex.IsSphere.frame_eq hx).symm).choose 0 1 2 3

theorem tetrahedronValue_eq {x : D.Simplex (Fin 4)} (hx : x.IsSphere v)
    {β : Fin 4 → Fin 4 → Fin 4 → Fin 4 → A}
    (h : x.toPre = (Simplex.const v _).toPre.rescale β) : tetrahedronValue hx = β 0 1 2 3 := by
  exact PreSimplex.rescale_apply _
    ((PreSimplex.exists_eq_rescale (Simplex.IsSphere.frame_eq hx).symm).choose_spec.symm.trans h)
    (i := 0) (j := 1) (l := 2) (m := 3) (by decide) (by decide) (by decide)

theorem rescale_const_one {β : Fin 4 → Fin 4 → Fin 4 → Fin 4 → A}
    (h : (Simplex.const v _).toPre = (Simplex.const v _).toPre.rescale β) :
    β 0 1 2 3 = 1 :=
  PreSimplex.rescale_apply _ (h.symm.trans (PreSimplex.rescale_one _).symm)
    (i := 0) (j := 1) (l := 2) (m := 3) (by decide) (by decide) (by decide)

end Pentagon
end CatLib.CategoricalGroup
