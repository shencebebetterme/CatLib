/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.Diagram

@[expose] public section

/-! # Simplicial maps from the nerve of a category

Naturality along the inclusions of edges, triangles and tetrahedra
recovers all labels of a diagram. The pre-simplex is therefore equal
to the given value on each chain, which also proves the pentagon.
-/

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
open DiagramData
variable {J : Type} [Category.{max u b c} J]
variable (φ : CategoryTheory.nerve J ⟶ D.nerve)

private theorem eq_id_comp_id {J : Type*} [Category* J] {a b : J} (f : a ⟶ b) : f = 𝟙 a ≫ f ≫ 𝟙 b := by simp

/-- The value of a simplicial map on a chain of morphisms. -/
abbrev value {n : ℕ} (σ : ComposableArrows J n) :
    D.Simplex (Fin (n + 1)) :=
  φ.app (op (SimplexCategory.mk n)) σ

theorem value_comp_monotone {m n : ℕ} (σ : ComposableArrows J n) (u : Fin (m + 1) →o Fin (n + 1)) :
    value φ (σ.whiskerLeft u.monotone.functor) = (value φ σ).pullback _ u :=
  ConcreteCategory.congr_hom (φ.naturality (SimplexCategory.mkHom u).op) σ

/-- The object that a simplicial map puts on a morphism. -/
abbrev mapObj {a b : J} (f : a ⟶ b) : C :=
  (value φ (ComposableArrows.mk₁ f)).edge 0 1 (Fin.zero_le _)

theorem edge_eq {n : ℕ} (σ : ComposableArrows J n) {i j : Fin (n + 1)} (p : i ≤ j) :
    (value φ σ).edge i j p = mapObj φ (σ.map (homOfLE p)) := by
  let u : Fin 2 →o Fin (n + 1) :=
    ⟨![i, j], Fin.monotone_iff_le_succ.2 (Fin.forall_fin_one.2 p)⟩
  have h : σ.whiskerLeft u.monotone.functor = ComposableArrows.mk₁ (σ.map (homOfLE p)) :=
    ComposableArrows.ext₁ rfl rfl (eq_id_comp_id _)
  have h' := value_comp_monotone φ σ u
  rw [h] at h'
  exact (congrArg (fun x => x.edge 0 1 (Fin.zero_le _)) h').symm

theorem mk₂_le {n : ℕ} {i j l : Fin (n + 1)} (p : i ≤ j) (q : j ≤ l) :
    Monotone (![i, j, l] : Fin 3 → Fin (n + 1)) :=
  Fin.monotone_iff_le_succ.2 (Fin.forall_fin_two.2 ⟨p, q⟩)

theorem mk₃_le {n : ℕ} {i j l m : Fin (n + 1)} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) :
    Monotone (![i, j, l, m] : Fin 4 → Fin (n + 1)) :=
  Fin.monotone_iff_le_succ.2 fun x => by fin_cases x <;> assumption

theorem triangle_heq {n : ℕ} (σ : ComposableArrows J n) {i j l : Fin (n + 1)} (p : i ≤ j)
    (q : j ≤ l) :
    HEq ((value φ σ).triangle p q)
      ((value φ (ComposableArrows.mk₂ (σ.map (homOfLE p)) (σ.map (homOfLE q)))).triangle
        (i := 0) (j := 1) (l := 2) (by decide) (by decide)) := by
  let u : Fin 3 →o Fin (n + 1) := ⟨![i, j, l], mk₂_le p q⟩
  have h : σ.whiskerLeft u.monotone.functor =
      ComposableArrows.mk₂ (σ.map (homOfLE p)) (σ.map (homOfLE q)) :=
    ComposableArrows.ext₂ rfl rfl rfl (eq_id_comp_id _) (eq_id_comp_id _)
  have h' := value_comp_monotone φ σ u
  rw [h] at h'
  exact (congr_arg_heq (fun x => x.triangle (i := (0 : Fin 3)) (j := 1) (l := 2) (by decide)
    (by decide)) h').symm

/-- The composite that a simplicial map puts on a commutative triangle. -/
def mapComp {a b c : J} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (p : f ≫ g = h) :
    S.Pairing (mapObj φ f) (mapObj φ g) (mapObj φ h) :=
  castComposite (edge_eq φ _ _) (edge_eq φ _ _) ((edge_eq φ _ _).trans (congrArg (mapObj φ) p))
    ((value φ (ComposableArrows.mk₂ f g)).triangle (i := 0) (j := 1) (l := 2) (by decide)
      (by decide))

theorem mapComp_heq {n : ℕ} (σ : ComposableArrows J n) {i j l : Fin (n + 1)} (p : i ≤ j)
    (q : j ≤ l) : HEq ((value φ σ).triangle p q) (mapComp φ (map_comp σ p q)) :=
  (triangle_heq φ σ p q).trans (castComposite_heq _ _ _ _).symm

theorem tetrahedron_heq {n : ℕ} (σ : ComposableArrows J n) {i j l m : Fin (n + 1)} (p : i ≤ j)
    (q : j ≤ l) (r : l ≤ m) :
    HEq ((value φ σ).tetrahedron p q r)
      ((value φ (ComposableArrows.mk₃ (σ.map (homOfLE p)) (σ.map (homOfLE q))
        (σ.map (homOfLE r)))).tetrahedron (i := 0) (j := 1) (l := 2) (m := 3) (by decide)
          (by decide) (by decide)) := by
  let u : Fin 4 →o Fin (n + 1) := ⟨![i, j, l, m], mk₃_le p q r⟩
  have h : σ.whiskerLeft u.monotone.functor =
      ComposableArrows.mk₃ (σ.map (homOfLE p)) (σ.map (homOfLE q)) (σ.map (homOfLE r)) :=
    ComposableArrows.ext₃ rfl rfl rfl rfl (eq_id_comp_id _) (eq_id_comp_id _) (eq_id_comp_id _)
  have h' := value_comp_monotone φ σ u
  rw [h] at h'
  exact (congr_arg_heq (fun x => x.tetrahedron (i := (0 : Fin 4)) (j := 1) (l := 2) (m := 3)
    (by decide) (by decide) (by decide)) h').symm

theorem exists_mapAssoc {a b c d : J} {f : a ⟶ b} {g : b ⟶ c} {l : c ⟶ d} {fg : a ⟶ c}
    {gl : b ⟶ d} {m : a ⟶ d} (p : f ≫ g = fg) (q : g ≫ l = gl) (p' : fg ≫ l = m)
    (q' : f ≫ gl = m) :
    ∃ α : S.Cell (mapComp φ p) (mapComp φ p') (mapComp φ q) (mapComp φ q'),
      HEq α ((value φ (ComposableArrows.mk₃ f g l)).tetrahedron (i := 0) (j := 1) (l := 2) (m := 3)
          (by decide) (by decide) (by decide)) := by
  subst p q q'
  let σ := ComposableArrows.mk₃ f g l
  have e : ∀ {i j : Fin 4} (h : i ≤ j), (value φ σ).edge i j h = mapObj φ (σ.map (homOfLE h)) :=
    fun h => edge_eq φ σ h
  refine exists_cell_heq (e (i := 0) (j := 1) (by decide)) (e (i := 1) (j := 2) (by decide))
    (e (i := 2) (j := 3) (by decide)) (e (i := 0) (j := 2) (by decide))
    (e (i := 1) (j := 3) (by decide)) (e (i := 0) (j := 3) (by decide))
    (mapComp_heq φ σ (i := 0) (j := 1) (l := 2) (by decide) (by decide)) ?_
    (mapComp_heq φ σ (i := 1) (j := 2) (l := 3) (by decide) (by decide))
    (mapComp_heq φ σ (i := 0) (j := 1) (l := 3) (by decide) (by decide)) _
  exact mapComp_heq φ σ (i := 0) (j := 2) (l := 3) (by decide) (by decide)

/-- The associativity isomorphism that a simplicial map puts on a chain of three morphisms. -/
def mapAssoc {a b c d : J} {f : a ⟶ b} {g : b ⟶ c} {l : c ⟶ d} {fg : a ⟶ c}
    {gl : b ⟶ d} {m : a ⟶ d} (p : f ≫ g = fg) (q : g ≫ l = gl) (p' : fg ≫ l = m)
    (q' : f ≫ gl = m) : S.Cell (mapComp φ p) (mapComp φ p') (mapComp φ q) (mapComp φ q') :=
  (exists_mapAssoc φ p q p' q').choose

theorem mapAssoc_heq {n : ℕ} (σ : ComposableArrows J n) {i j l m : Fin (n + 1)} (p : i ≤ j)
    (q : j ≤ l) (r : l ≤ m) :
    HEq ((value φ σ).tetrahedron p q r)
      (mapAssoc φ (map_comp σ p q) (map_comp σ q r) (map_comp σ (p.trans q) r)
        (map_comp σ p (q.trans r))) :=
  (tetrahedron_heq φ σ p q r).trans (exists_mapAssoc φ _ _ _ _).choose_spec.symm

/-- Recover the labels of the diagram before imposing coherence. -/
def labels : DiagramData S J where
  obj f := mapObj φ f
  comp p := mapComp φ p
  assoc p q r s := mapAssoc φ p q r s

theorem labels_onChain {n : ℕ} (σ : ComposableArrows J n) :
    (labels φ).onChain σ = (value φ σ).toPre :=
  PreSimplex.ext'
    (SimplexFrame.ext' (funext fun _ => funext fun _ => funext fun p => (edge_eq φ σ p).symm)
      fun p q => (mapComp_heq φ σ p q).symm)
    fun p q r => (mapAssoc_heq φ σ p q r).symm

/-- Extract a coherent diagram by evaluating the map on chains. -/
def ofMap : D.Diagram J where
  toDiagramData := labels φ
  coherent σ _ _ _ _ _ p q r s := by
    rw [labels_onChain]
    exact (value φ σ).pentagon p q r s

variable (x : D.Diagram J)
/-- The data of the map of given data are those data. -/
@[simp]
theorem ofMap_toMap : ofMap x.toMap = x := by
  refine ext' (fun f => rfl) ?_ ?_
  · intro a b c f g h p
    subst p
    exact (mapComp_heq x.toMap (ComposableArrows.mk₂ f g) (i := 0) (j := 1) (l := 2)
      (by decide) (by decide)).symm
  · intro a b c d f g l fg gl m p q p' q'
    subst p q q'
    exact (exists_mapAssoc x.toMap rfl rfl p' rfl).choose_spec

@[simp] theorem toMap_ofMap : (ofMap φ).toMap = φ := by
  ext ⟨⟨n⟩⟩ σ
  exact Simplex.toPre_injective (labels_onChain φ σ)

/-- The nerve records precisely the coherent diagrams on a category. -/
def equiv : D.Diagram J ≃ (CategoryTheory.nerve J ⟶ D.nerve) where
  toFun := toMap
  invFun := ofMap
  left_inv := ofMap_toMap
  right_inv := toMap_ofMap

end Diagram

end Pentagon
end CatLib.CategoricalGroup
