/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:53:36 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Pentagon.Classification

/-! # Recovering the degree and tensorator from normalized maps

Normal pseudofunctors on the scalar skeleton have no independent
compositors, and the tensorator is unique whenever it exists. Thus
the only comparison still to classify is the three-input modification.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pointed.Pentagon
open CategoryTheory
open scoped Bicategory CategoryTheory.Prod Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {G : Type u} {H : Type w} {A : Type v} [Group G] [Group H] [CommGroup A]

local notation "V" => Vertex G A
local notation "W" => Vertex H A

omit [Group G] [Group H] in
/-- Normality forces the compositor on every pair of 1-cells to be the identity. -/
theorem normal_compositor (F : (V) ⥤ᵖ (W))
    (n : ∀ x, ((F.mapId x).hom : A) = 1) {x y z : V} (f : x ⟶ y) (g : y ⟶ z) :
    ((F.mapComp f g).hom : A) = 1 := by
  obtain rfl := Vertex.ext f.eq
  obtain rfl := Vertex.ext g.eq
  obtain rfl : f = 𝟙 x := @Subsingleton.elim (Arrow x x) _ _ _
  obtain rfl : g = 𝟙 x := @Subsingleton.elim (Arrow x x) _ _ _
  have h := F.map₂_left_unitor (𝟙 x)
  change (F.map₂ (𝟙 (𝟙 x)) : A) =
    ((F.mapComp (𝟙 x) (𝟙 x)).hom : A) * (((F.mapId x).hom : A) * 1) at h
  have hi : (F.map₂ (𝟙 (𝟙 x)) : A) = 1 := F.map₂_id _
  simpa only [hi, n, mul_one] using h.symm

omit [Group G] [Group H] in
/-- A normal scalar-preserving pseudofunctor agrees with the relabelling
induced by its object map. -/
theorem normal_eq_relabel (F : (V) ⥤ᵖ (W))
    (two : ∀ {x y : V} {f g : x ⟶ y} (η : f ⟶ g), (F.map₂ η : A) = η)
    (n : ∀ x, ((F.mapId x).hom : A) = 1) :
    F = relabel A (fun a => (F.obj ⟨a⟩).degree) :=
  eq_relabel F two n (normal_compositor F n)

omit [Group G] [Group H] in
/-- On a source with at most one 1-cell and no 1-cells between distinct
objects, a pseudonatural transformation into the scalar skeleton is unique. -/
theorem transformation_unique {B : Type*} [Bicategory B] {F K : B ⥤ᵖ (W)}
    (discrete : ∀ {x y : B}, (x ⟶ y) → x = y)
    (thin : ∀ x : B, ∀ f : x ⟶ x, f = 𝟙 x) (s t : F ⟶ K) : s = t := by
  have h (x y : B) (f : x ⟶ y) : ((s.naturality f).hom : A) = (t.naturality f).hom := by
    obtain rfl := discrete f
    rw [thin x f]
    have a := s.naturality_id x
    have b := t.naturality_id x
    apply mul_right_cancel (b := ((K.mapId x).hom : A))
    exact a.trans b.symm
  obtain ⟨p,u,_,_,_⟩ := s
  obtain ⟨q,v,_,_,_⟩ := t
  obtain rfl : p = q := by
    funext x
    exact @Subsingleton.elim (Arrow (F.obj x) (K.obj x)) _ _ _
  obtain rfl : @u = @v := by
    funext x y f
    exact Iso.ext (h x y f)
  rfl

/-- Any pseudonatural tensorator forces the degree function to be multiplicative
and agrees with the canonical tensorator for that homomorphism. -/
theorem tensorator_unique {f : G → H}
    (t : targetProduct A f ⟶ (tensor G A).comp (relabel A f)) :
    t = tensorator A (degreeHom A t) :=
  by
    refine transformation_unique ?_ ?_ t _
    · intro x y a
      exact Prod.ext (Vertex.ext a.1.eq) (Vertex.ext a.2.eq)
    · intro x a
      exact Prod.ext (@Subsingleton.elim (Arrow x.1 x.1) _ _ _)
        (@Subsingleton.elim (Arrow x.2 x.2) _ _ _)

/-- Tensor inverses of all degrees exist in the groupoid, on both sides. -/
theorem tensor_inverse (x : V) :
    ∃ y : Vertex G A, Nonempty (Bicategory.Equivalence ((tensor G A).obj (x,y)) (gray G A).unit) ∧
      Nonempty (Bicategory.Equivalence ((tensor G A).obj (y,x)) (gray G A).unit) :=
  ⟨⟨x.degree⁻¹⟩, ⟨arrowEquivalence ⟨mul_inv_cancel x.degree⟩⟩,
    ⟨arrowEquivalence ⟨inv_mul_cancel x.degree⟩⟩⟩

/-- A twist admits a monoidal biequivalence to the trivial model iff its
class vanishes. Changing degree labels cannot remove a nonzero class. -/
theorem equivalent_trivial_iff {G A : Type u} [Group G] [CommGroup A] (M : Model G A) :
    Nonempty (MonoidalBiequivalence M (Model.trivial G A)) ↔ M.cocycle.cohomologyClass = 0 := by
  have zero (e : G ≃* G) :
      (pullback_cocycle (Model.trivial G A).cocycle e.toMonoidHom).cohomologyClass = 0 := by
    apply IsFourCocycle.cohomologyClass_eq_zero_iff _ |>.mpr
    exact ⟨fun _ _ _ => 1, fun _ _ _ _ => by change (1 : A) = _; simp [fourCoboundary]⟩
  rw [classification]
  exact ⟨fun ⟨e,h⟩ => h.trans (zero e), fun h =>
    ⟨MulEquiv.refl G, h.trans (zero _).symm⟩⟩

end CatLib.TwoCategory.Pointed.Pentagon
