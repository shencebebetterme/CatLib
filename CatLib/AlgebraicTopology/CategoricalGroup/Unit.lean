/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.Products
public import CatLib.CategoryTheory.Monoidal.UnitEdge
public import CatLib.CategoryTheory.Monoidal.Duality.Invertible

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

namespace SimplexFrame

variable (x : SimplexFrame S ι)

/-- The morphism named by a triangle. -/
abbrev cls {i j l : ι} (p : i ≤ j) (q : j ≤ l) :
    (x.edge i j p) ⊗ (x.edge j l q) ⟶ (x.edge i l (p.trans q)) :=
  S.hom (x.triangle p q)

/-- The associativity square on four vertices commutes. -/
def Square {i j l m : ι} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) : Prop :=
  x.cls p q ▷ (x.edge l m r) ≫ x.cls (p.trans q) r =
    (α_ _ _ _).hom ≫ (x.edge i j p) ◁ x.cls q r ≫
      x.cls p (q.trans r)

theorem nonempty_tetrahedron_iff {i j l m : ι} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) :
    Nonempty (x.Tetrahedron p q r) ↔ x.Square p q r :=
  S.square _ _ _ _

theorem square_of_pullback_eq {y : D.Simplex κ} {f : κ →o ι} (h : x.pullback f = y.toFrame)
    {i j l m : κ} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) :
    x.Square (f.monotone p) (f.monotone q) (f.monotone r) := by
  have h' : Nonempty ((x.pullback f).Tetrahedron p q r) := by
    rw [h]
    exact ⟨y.tetrahedron p q r⟩
  exact (x.nonempty_tetrahedron_iff _ _ _).1 h'

/-- The identification of the object at a vertex with the unit. -/
def unitIso (a : ι) : (x.edge a a le_rfl) ≅ 𝟙_ C :=
  have := S.group.groupoid
  haveI := (S.group.invertible (x.edge a a le_rfl)).isEquivalence_tensorRight
  (tensorRight (x.edge a a le_rfl)).preimageIso
    (asIso (x.cls (le_refl a) le_rfl) ≪≫ (λ_ _).symm)

theorem unitEdgeLeft_unitIso (a : ι) :
    unitEdgeLeft (x.unitIso a) (x.edge a a le_rfl) =
      x.cls (le_refl a) le_rfl := by
  have := S.group.groupoid
  have := (S.group.invertible (x.edge a a le_rfl)).isEquivalence_tensorRight
  change (tensorRight _).map ((tensorRight _).preimageIso _).hom ≫ _ = _
  rw [Functor.preimageIso_hom, Functor.map_preimage]
  simp

/-- The triangles with a repeated vertex name the canonical morphisms. -/
def IsUnital : Prop :=
  ∀ {a b : ι} (h : a ≤ b),
    x.cls le_rfl h = unitEdgeLeft (x.unitIso a) _ ∧
      x.cls h le_rfl = unitEdgeRight (x.unitIso b) _

theorem cls_eq_unitEdgeLeft {a b : ι} (h : a ≤ b)
    (hsq : x.Square (le_refl a) le_rfl h) :
    x.cls le_rfl h = unitEdgeLeft (x.unitIso a) _ := by
  have := S.group.groupoid
  refine eq_unitEdgeLeft _ _ ?_
  rw [x.unitEdgeLeft_unitIso a]
  exact hsq

theorem cls_eq_unitEdgeRight {a b : ι} (h : a ≤ b)
    (hsq : x.Square h (le_refl b) le_rfl) :
    x.cls h le_rfl = unitEdgeRight (x.unitIso b) _ := by
  have := S.group.groupoid
  refine eq_unitEdgeRight _ _ ?_
  rw [x.unitEdgeLeft_unitIso b]
  exact hsq

variable {x}

/-- In a unital frame every square with a repeated vertex commutes. -/
theorem IsUnital.square (hu : x.IsUnital) {i j l m : ι} (p : i ≤ j) (q : j ≤ l)
    (r : l ≤ m) (h : i = j ∨ j = l ∨ l = m) : x.Square p q r := by
  unfold Square
  rcases h with rfl | rfl | rfl
  · rw [(hu q).1, (hu (q.trans r)).1]
    exact assoc_unitEdge_first _ _
  · rw [(hu p).2, (hu r).1]
    exact assoc_unitEdge_middle _ _
  · rw [(hu q).2, (hu (p.trans q)).2]
    exact assoc_unitEdge_last _ _

end SimplexFrame

end CatLib.CategoricalGroup
