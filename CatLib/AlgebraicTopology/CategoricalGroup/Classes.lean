/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:35:03 +08:00
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.RelatedEquivalence
public import CatLib.AlgebraicTopology.Realization.PointedMaps

@[expose] public section

/-!
# Classes of diagrams and pointed homotopy classes

All presentations at the base vertex are allowed in a diagram.
A path labelled by the unit changes that vertex to the specified
one. On the resulting based diagrams the cylinder relation is
precisely homotopy relative to the vertex.
-/

noncomputable section

namespace CatLib.CategoricalGroup.Pentagon.Diagram
open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
universe v u w b c
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {A : Type w} [CommGroup A] {S : Products.{v,u,w,b,c} C A}
  {D : Pentagon S} {J : Type} [Category.{max u b c} J]

variable (D) in
/-- The base vertex is preserved up to a vertical unit. -/
def relation (j : J) : Setoid (D.Diagram J) :=
  ⟨Related j, related_equivalence j⟩

variable (D) in
/-- Classes of coherent diagrams, with one distinguished object of the source. -/
abbrev Classes (j : J) := Quotient (relation D j)

/-- The class of a diagram. -/
def classOf (j : J) (x : D.Diagram J) : Classes D j :=
  Quotient.mk (relation D j) x

theorem classOf_eq_iff (j : J) (x y : D.Diagram J) :
    classOf j x = classOf j y ↔ Related j x y := Quotient.eq

theorem classOf_surjective (j : J) : Function.Surjective (classOf (D := D) j) :=
  fun a => Quotient.inductionOn a fun x => ⟨x,rfl⟩

/-- A presentation by algebraic data modulo their own equivalence relation.
The cylinder test gives injectivity. Surjectivity only requires a choice of
presentation up to a cylinder preserving the distinguished point. -/
def classesEquiv {X : Type*} (j : J) (R : Setoid X) (d : X → D.Diagram J)
    (e : ∀ x y, R.r x y ↔ Related j (d x) (d y))
    (h : ∀ y, ∃ x, Related j (d x) y) : Quotient R ≃ Classes D j := by
  let f : Quotient R → Classes D j :=
    Quotient.lift (fun x => classOf j (d x))
      (fun x y a => (classOf_eq_iff _ _ _).mpr ((e x y).mp a))
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y
    exact Quotient.inductionOn₂ x y fun a b w =>
      Quotient.sound ((e a b).mpr ((classOf_eq_iff j _ _).mp w))
  · intro t
    obtain ⟨y,rfl⟩ := classOf_surjective j t
    obtain ⟨x,hx⟩ := h y
    exact ⟨Quotient.mk _ x,(classOf_eq_iff j _ _).mpr hx⟩

variable (j : J) (p : D.nerve _⦋0⦌)

universe r
abbrev baseVertex {L : Type} [Category.{r} L] (j : L) : CategoryTheory.nerve L _⦋0⦌ := ComposableArrows.mk₀ j
local notation "i₀" => baseVertex j
local notation "A₀" => Subcomplex.ofSimplex i₀

abbrev Based (j : J) (p : D.nerve _⦋0⦌) :=
  {φ : CategoryTheory.nerve J ⟶ D.nerve // φ.app (op ⦋0⦌) (ComposableArrows.mk₀ j) = p}

abbrev BasedHomotopic (φ ψ : Based j p) : Prop :=
  ∃ K : CategoryTheory.nerve J ⊗ Δ[1] ⟶ D.nerve, ι₀ ≫ K = φ.1 ∧ ι₁ ≫ K = ψ.1 ∧
    (A₀).ι ▷ Δ[1] ≫ K = fst _ _ ≫ (A₀).ι ≫ φ.1

/-- Discard the based normalization, retaining the cylinder class. -/
def basedEquiv : Quot (BasedHomotopic j p) ≃ Classes D j := by
  let f : Quot (BasedHomotopic j p) → Classes D j :=
    Quot.lift (fun φ => classOf j (ofMap φ.1))
      (fun φ ψ h => (classOf_eq_iff j _ _).mpr
        ((related_iff_exists_homotopy j φ.1 ψ.1 (φ.2.trans ψ.2.symm)).mpr h))
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y
    induction x using Quot.inductionOn with
    | _ φ =>
      induction y using Quot.inductionOn with
      | _ ψ =>
        intro h
        exact Quot.sound ((related_iff_exists_homotopy j φ.1 ψ.1 (φ.2.trans ψ.2.symm)).mp
          ((classOf_eq_iff j _ _).mp h))
  · intro a
    obtain ⟨x,rfl⟩ := classOf_surjective j a
    obtain ⟨y,hy,h⟩ := exists_related j x p
    refine ⟨Quot.mk _ ⟨y.toMap,hy⟩,?_⟩
    change classOf j (ofMap y.toMap) = classOf j x
    rw [ofMap_toMap,classOf_eq_iff]
    exact h.symm

/-- Realization on based representatives computes the equivalence. -/
theorem exists_classification :
    ∃ e : Classes D j ≃ PointedHomotopyClasses (pointedRealization i₀) (pointedRealization p),
      ∀ (φ : Based j p) (f : pointedRealization i₀ ⟶ pointedRealization p),
        f.right = SSet.toTop.map φ.1 →
        e (classOf j (ofMap φ.1)) = PointedTopCat.homotopyClass f := by
  have := D.kanComplex
  obtain ⟨e,h⟩ := SSet.exists_quot_equiv_pointedHomotopyClasses i₀ p
  refine ⟨(basedEquiv j p).symm.trans e, fun φ f hf => ?_⟩
  change e ((basedEquiv j p).symm (basedEquiv j p (Quot.mk _ φ))) = _
  rw [Equiv.symm_apply_apply]
  exact h φ f hf

end CatLib.CategoricalGroup.Pentagon.Diagram
