/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:53:32 +08:00
-/
module

public import CatLib.AlgebraicTopology.Realization.ClassAlongEdge
public import CatLib.AlgebraicTopology.Realization.HomotopyGroups
public import CatLib.HigherCategory.Nerve

@[expose] public section

/-! # The classifying space of a discrete group

A simplex in a nerve is determined by its spine. In dimension at least
two every edge of a sphere is therefore degenerate. In the nerve of a
single-object groupoid the triangles give precisely the group law.
-/

open CategoryTheory Simplicial
open scoped Topology

universe u v

namespace CategoryTheory.nerve

variable {C : Type u} [Category.{v} C]

private lemma hom_congr {x y : ComposableArrows C 1} (h : x = y) :
    x.hom = eqToHom (Functor.congr_obj h 0) ≫ y.hom ≫ eqToHom (Functor.congr_obj h.symm 1) := by
  subst y
  simp

/-- A sphere of dimension at least two in the nerve of any category is constant. -/
theorem eq_constSimplex_of_isSphere {n : ℕ} {b : (nerve C) _⦋0⦌} {s : (nerve C) _⦋n+2⦌}
    (hs : SSet.IsSphere b s) : s = SSet.constSimplex b (n + 2) := by
  let i := SimplexCategory.mkOfSucc (0 : Fin (n + 2))
  have hi : ¬ Function.Surjective i := by
    intro h
    have := Fintype.card_le_of_surjective i h
    change Fintype.card (Fin (n + 3)) ≤ Fintype.card (Fin 2) at this
    simp at this
  have he := (hs.map_eq i hi).trans (SSet.map_constSimplex b i).symm
  exact ComposableArrows.ext_succ (Functor.congr_obj he 0)
    ((hs 0).trans (SSet.δ_constSimplex b 0).symm) (hom_congr he)

/-- The realization of a groupoid has trivial higher homotopy groups. -/
theorem subsingleton_pi {D : Type u} [Groupoid.{v} D] (b : (nerve D) _⦋0⦌) (n : ℕ) :
    Subsingleton (π_ (n + 2) (SSet.toTop.obj (nerve D)) (SSet.realizationPoint b)) := by
  have := HigherCat.kanComplex_nerve_of_groupoid D
  exact SSet.subsingleton_pi_of_forall_sphere fun _ h => eq_constSimplex_of_isSphere h

end CategoryTheory.nerve

namespace CatLib.nerveClassifyingSpace

variable (G : Type u) [Group G]

abbrev vertex : (nerve (SingleObj G)) _⦋0⦌ := ComposableArrows.mk₀ (SingleObj.star G)

theorem vertex_eq (x : (nerve (SingleObj G)) _⦋0⦌) : x = vertex G :=
  ComposableArrows.ext₀ (Subsingleton.elim _ _)

theorem pathConnected : PathConnectedSpace (nerveClassifyingSpace G).right :=
  SSet.pathConnectedSpace_toTop (v := vertex G) fun x =>
    ⟨SSet.constSimplex (vertex G) 1, vertex_eq G _, (vertex_eq G _).trans (vertex_eq G x).symm⟩

/-- The product of consecutive arrows in the nerve is written in
composition order, so we read each arrow as its inverse. -/
def edgeValue (s : (nerve (SingleObj G)) _⦋1⦌) : G := (s.hom : G)⁻¹

theorem edgeValue_triangle (y : (nerve (SingleObj G)) _⦋2⦌) :
    edgeValue G ((nerve (SingleObj G)).δ 2 y) *
      edgeValue G ((nerve (SingleObj G)).δ 0 y) =
      edgeValue G ((nerve (SingleObj G)).δ 1 y) := by
  change ComposableArrows (SingleObj G) 2 at y
  change (y.map' 0 1 : G)⁻¹ * (y.map' 1 2 : G)⁻¹ = (y.map' 0 2 : G)⁻¹
  rw [y.map'_comp 0 1 2, SingleObj.comp_as_mul, mul_inv_rev]

theorem edgeValue_injective : Function.Injective (edgeValue G) := by
  intro x y h
  have h' : (x.hom : G) = y.hom := inv_injective h
  exact ComposableArrows.ext₁ rfl rfl (by simpa using h')

theorem edgeValue_const : edgeValue G (SSet.constSimplex (vertex G) 1) = 1 := by
  change (1 : G)⁻¹ = 1
  exact inv_one

theorem fundamentalGroup :
    Nonempty (π_ 1 (nerveClassifyingSpace G).right (nerveClassifyingSpace G).pt ≃* G) := by
  have := HigherCat.kanComplex_nerve_of_groupoid (SingleObj G)
  refine SSet.nonempty_pi_mulEquiv (v := vertex G) (n := 0)
    (fun s => edgeValue G s.1) ?_ ?_ ?_
  · intro g
    let e := ComposableArrows.mk₁ (show SingleObj.star G ⟶ SingleObj.star G from g⁻¹)
    refine ⟨⟨e, fun _ => (vertex_eq G _).trans (vertex_eq G _).symm⟩, ?_⟩
    exact inv_inv g
  · intro y _ a b c ha hb hc
    rw [← ha, ← hb, ← hc]
    exact edgeValue_triangle G y
  · intro s hs
    have he := edgeValue_injective G (hs.trans (edgeValue_const G).symm)
    exact ⟨SSet.constSimplex (vertex G) 2, (SSet.δ_constSimplex _ _).trans he.symm,
      fun i _ => SSet.δ_constSimplex _ i⟩

theorem higher (n : ℕ) :
    Subsingleton (π_ (n + 2) (nerveClassifyingSpace G).right (nerveClassifyingSpace G).pt) :=
  nerve.subsingleton_pi (vertex G) n

end CatLib.nerveClassifyingSpace
