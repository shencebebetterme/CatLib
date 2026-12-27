/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.Vertex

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

open PartialSimplex
namespace Pentagon
namespace Simplex

/-- The degenerate simplex at a vertex. -/
def const (v : D.Simplex (Fin 1)) (ι : Type) [LinearOrder ι] : D.Simplex ι :=
  v.pullback D ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

/-- The face opposite to a vertex. -/
def face {n : ℕ} (x : D.Simplex (Fin (n + 2))) (i : Fin (n + 2)) : D.Simplex (Fin (n + 1)) :=
  x.pullback D (SimplexCategory.δ i).toOrderHom

/-- A sphere, expressed directly on the data of simplices. -/
abbrev IsSphere {n : ℕ} (x : D.Simplex (Fin (n + 2))) (v : D.Simplex (Fin 1)) : Prop :=
  SSet.IsSphere (X := D.nerve) v (n := n) x

variable {ι : Type} [LinearOrder ι] {x y : D.Simplex ι}
theorem edge_congr (h : x = y) {i j : ι} (p : i ≤ j) : x.edge i j p = y.edge i j p := by
  subst h; rfl

end Simplex

variable {v : D.Simplex (Fin 1)}

namespace Simplex.IsSphere

variable {n : ℕ} {x : D.Simplex (Fin (n + 2))}

/-- A sphere is degenerate along a map that misses a vertex. -/
theorem pullback_eq_const (hx : x.IsSphere v) {ι : Type} [LinearOrder ι] (g : ι →o Fin (n + 2))
    {u : Fin (n + 2)} (h : ∀ a, g a ≠ u) : x.pullback D g = const v ι := by
  choose g' hg' using fun a => Fin.exists_succAbove_eq (h a)
  let g'' : ι →o Fin (n + 1) := ⟨g', fun a b hab =>
    Fin.succAbove_le_succAbove_iff.1 (((hg' a).trans_le (g.monotone hab)).trans_eq (hg' b).symm)⟩
  have e : (SimplexCategory.δ u).toOrderHom.comp g'' = g := OrderHom.ext _ _ (funext hg')
  rw [← e]
  exact congrArg (fun y => Simplex.pullback D y g'') (hx u)

/-- The edges of a sphere at vertices that miss a vertex. -/
theorem edge_eq (hx : x.IsSphere v) {i j : Fin (n + 2)} (p : i ≤ j) {u : Fin (n + 2)}
    (hi : i ≠ u) (hj : j ≠ u) : x.edge i j p = v.edge 0 0 le_rfl :=
  edge_congr (hx.pullback_eq_const (pairMap p) (u := u) fun a => by fin_cases a <;> assumption)
    (i := 0) (j := 1) (by decide)

end Simplex.IsSphere

/-- The vertex `v` on the boundary of a simplex. -/
def degenerateBoundary (v : D.Simplex (Fin 1)) (n : ℕ) : PartialSimplex D (Fin (n + 2)) where
  Mem f := ∃ u, ∀ a, f a ≠ u
  mem_comp g := fun ⟨u, hu⟩ => ⟨u, fun a => hu (g a)⟩
  simplex _ _ := Simplex.const v _
  simplex_comp _ _ _ := rfl

/-- The boundary of a simplex with last face a sphere and the other faces degenerate. -/
def sphereCap {n : ℕ} (s : D.Simplex (Fin (n + 2))) (hs : s.IsSphere v) :
    PartialSimplex D (Fin (n + 3)) where
  Mem f := ∃ u, ∀ a, f a ≠ u
  mem_comp g := fun ⟨u, hu⟩ => ⟨u, fun a => hu (g a)⟩
  simplex {m} f _ :=
    if h : ∀ a, f a ≠ Fin.last (n + 2) then
      s.pullback D ⟨fun a => (f a).castPred (h a), fun _ _ hab => f.monotone hab⟩
    else Simplex.const v _
  simplex_comp f hf g := by
    by_cases h : ∀ a, f a ≠ Fin.last (n + 2)
    · rw [dite_eq_left h]
      refine (dite_eq_left ?_).trans ?_
      · exact fun a => h (g a)
      · rfl
    · rw [dite_eq_right h]
      by_cases h' : ∀ a, f.comp g a ≠ Fin.last (n + 2)
      · refine (dite_eq_left h').trans ?_
        obtain ⟨u, hu⟩ := hf
        have hu' : u ≠ Fin.last (n + 2) := fun e => h fun a => e ▸ hu a
        exact hs.pullback_eq_const _ (u := u.castPred hu') fun a e =>
          hu (g a) (Fin.castPred_inj (hi := h' a) (hj := hu').1 e)
      · exact (dite_eq_right h').trans rfl

theorem hasVertices_degenerateBoundary (v : D.Simplex (Fin 1)) (n : ℕ) :
    (degenerateBoundary v n).HasVertices := fun a =>
  (exists_ne a).imp fun _ hu _ => hu.symm

theorem hasVertices_sphereCap {n : ℕ} {s : D.Simplex (Fin (n + 2))} (hs : s.IsSphere v) :
    (sphereCap s hs).HasVertices := fun a =>
  (exists_ne a).imp fun _ hu _ => hu.symm

theorem face_eq_of_extends_degenerateBoundary {n : ℕ} {z : D.Simplex (Fin (n + 2))}
    (hz : (degenerateBoundary v n).Extends z) : z.IsSphere v := fun u =>
  hz (SimplexCategory.δ u).toOrderHom ⟨u, Fin.succAbove_ne u⟩

theorem sphereCap_simplex_last {n : ℕ} {s : D.Simplex (Fin (n + 2))} (hs : s.IsSphere v)
    (hm : (sphereCap s hs).Mem (SimplexCategory.δ (Fin.last (n + 2))).toOrderHom) :
    (sphereCap s hs).simplex (SimplexCategory.δ (Fin.last (n + 2))).toOrderHom hm = s := by
  refine (dite_eq_left fun a => Fin.succAbove_ne _ a).trans ?_
  exact congrArg (Simplex.pullback D s) (show _ = OrderHom.id from OrderHom.ext _ _
    (funext fun a => Fin.ext (by simp [SimplexCategory.δ])))

theorem sphereCap_simplex_of_ne {n : ℕ} {s : D.Simplex (Fin (n + 2))} (hs : s.IsSphere v)
    {u : Fin (n + 3)} (hu : u ≠ Fin.last (n + 2))
    (hm : (sphereCap s hs).Mem (SimplexCategory.δ u).toOrderHom) :
    (sphereCap s hs).simplex (SimplexCategory.δ u).toOrderHom hm = Simplex.const v _ := by
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hu.symm
  exact dite_eq_right fun h => h a ha

theorem face_eq_of_extends_sphereCap {n : ℕ} {s : D.Simplex (Fin (n + 2))} {hs : s.IsSphere v}
    {z : D.Simplex (Fin (n + 3))} (hz : (sphereCap s hs).Extends z) :
    z.face (Fin.last (n + 2)) = s ∧ ∀ u ≠ Fin.last (n + 2), z.face u = Simplex.const v _ := by
  refine ⟨?_, fun u hu => ?_⟩
  · exact (hz (SimplexCategory.δ _).toOrderHom ⟨_, Fin.succAbove_ne _⟩).trans
      (sphereCap_simplex_last hs _)
  · exact (hz (SimplexCategory.δ u).toOrderHom ⟨_, Fin.succAbove_ne u⟩).trans
      (sphereCap_simplex_of_ne hs hu _)

namespace Simplex

/-- A simplex is determined by its edges, triangles and tetrahedra. -/
theorem ext_of_data {ι : Type} [LinearOrder ι] {x y : D.Simplex ι}
    (he : ∀ i j p, x.edge i j p = y.edge i j p)
    (ht : ∀ {i j l : ι} (p : i ≤ j) (q : j ≤ l), HEq (x.triangle p q) (y.triangle p q))
    (ha : ∀ {i j l m : ι} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m),
      HEq (x.tetrahedron p q r) (y.tetrahedron p q r)) : x = y := by
  exact toPre_injective (PreSimplex.ext'
    (SimplexFrame.ext' (funext fun i => funext fun j => funext fun p => he i j p) ht) ha)

/-- Four vertices of a simplex with at least five vertices lie in a face. -/
theorem exists_lifts {n : ℕ} (i j l m : Fin (n + 5)) :
    ∃ (u : Fin (n + 5)) (i' j' l' m' : Fin (n + 4)), u.succAbove i' = i ∧ u.succAbove j' = j ∧
      u.succAbove l' = l ∧ u.succAbove m' = m := by
  obtain ⟨u, hu⟩ : ∃ u, u ∉ ({i, j, l, m} : Finset (Fin (n + 5))) := by
    by_contra! h
    have h4 : ({i, j, l, m} : Finset (Fin (n + 5))).card ≤ 4 := Finset.card_le_four
    rw [Finset.eq_univ_of_forall h, Finset.card_univ, Fintype.card_fin] at h4
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
  obtain ⟨i', hi⟩ := Fin.exists_succAbove_eq (Ne.symm hu.1)
  obtain ⟨j', hj⟩ := Fin.exists_succAbove_eq (Ne.symm hu.2.1)
  obtain ⟨l', hl⟩ := Fin.exists_succAbove_eq (Ne.symm hu.2.2.1)
  obtain ⟨m', hm⟩ := Fin.exists_succAbove_eq (Ne.symm hu.2.2.2)
  exact ⟨u, i', j', l', m', hi, hj, hl, hm⟩

/-- From dimension four on a simplex is determined by its faces. -/
theorem eq_of_face_eq {n : ℕ} {x y : D.Simplex (Fin (n + 5))} (h : ∀ i, x.face i = y.face i) :
    x = y := by
  refine ext_of_data (fun i j p => ?_) (fun {i j l} p q => ?_) fun {i j l m} p q r => ?_
  · obtain ⟨u, i', j', -, -, rfl, rfl, -, -⟩ := exists_lifts i j j j
    exact edge_congr (h u) (Fin.succAbove_le_succAbove_iff.1 p)
  · obtain ⟨u, i', j', l', -, rfl, rfl, rfl, -⟩ := exists_lifts i j l l
    exact heq_triangle (h u) (Fin.succAbove_le_succAbove_iff.1 p)
      (Fin.succAbove_le_succAbove_iff.1 q)
  · obtain ⟨u, i', j', l', m', rfl, rfl, rfl, rfl⟩ := exists_lifts i j l m
    exact heq_tetrahedron (h u) (Fin.succAbove_le_succAbove_iff.1 p)
      (Fin.succAbove_le_succAbove_iff.1 q) (Fin.succAbove_le_succAbove_iff.1 r)

/-- The only sphere of dimension at least four is the degenerate simplex. -/
theorem IsSphere.eq_const {n : ℕ} {x : D.Simplex (Fin (n + 5))} {v : D.Simplex (Fin 1)}
    (hx : x.IsSphere v) : x = const v _ :=
  eq_of_face_eq fun i => (hx i).trans rfl

end Simplex

/-- The nerve has no higher homotopy groups beyond the third. -/
theorem higher (v : D.Simplex (Fin 1)) (n : ℕ) :
    Subsingleton (HomotopyGroup.Pi (n + 4) (SSet.toTop.obj D.nerve)
      (SSet.realizationPoint (X := D.nerve) v)) := by
  have := D.kanComplex
  exact SSet.subsingleton_pi_of_forall_sphere (X := D.nerve) (v := v)
    (n := n + 3) fun _ hx => Simplex.IsSphere.eq_const (n := n) (D := D) hx

/-- All homotopy groups of the nerve in degrees at least four are trivial. -/
theorem higher_of_four_le (v : D.Simplex (Fin 1)) (n : ℕ) (hn : 4 ≤ n) :
    Subsingleton (HomotopyGroup.Pi n (SSet.toTop.obj D.nerve)
      (SSet.realizationPoint (X := D.nerve) v)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact D.higher v m

end Pentagon

end CatLib.CategoricalGroup
