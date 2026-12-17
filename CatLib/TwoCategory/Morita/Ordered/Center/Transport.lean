/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:49:30 +08:00
-/
module

public import CatLib.TwoCategory.Morita.Ordered.Center.Basic

/-! # Transport of central elements by inverse bimodules

The two equations `x ≫ y = 𝟙 S`, `y ≫ x = 𝟙 T` are the relative tensor
product identities for inverse bimodules. Conjugation sends a central
element `z` to `y ≫ z ≫ x`, whose value in the ambient ordered monoid
is `x.val * z.val * y.val`. No commutativity of that monoid is used.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray.Ordered.Alg
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
universe u
variable {P : Type u} [PartialOrder P] [Monoid P] [MulLeftMono P] [MulRightMono P]
    {S T U V : Alg P}

/-- Conjugation of a corner element by a pair of bimodules. -/
def conjugate (x : S ⟶ T) (y : T ⟶ S) (z : S ⟶ S) : T ⟶ T :=
  y ≫ z ≫ x

theorem conjugate_val (x : S ⟶ T) (y : T ⟶ S) (z : S ⟶ S) :
    (conjugate x y z).val = x.val * z.val * y.val := rfl

theorem conjugate_mono (x : S ⟶ T) (y : T ⟶ S) : Monotone (conjugate x y) :=
  fun _ _ h => comp_mono le_rfl (comp_mono h le_rfl)

section
variable (x : S ⟶ T) (y : T ⟶ S) (hx : x ≫ y = 𝟙 S) (hy : y ≫ x = 𝟙 T)

include hx in
theorem cancel_pair (u : S ⟶ U) : x ≫ y ≫ u = u := by
  rw [← comp_assoc, hx, id_comp]

include hx in
theorem unconjugate (z : S ⟶ S) :
    conjugate y x (conjugate x y z) = z := by
  simp only [conjugate, comp_assoc, hx, cancel_pair x y hx, comp_id]

include hx in
theorem conjugate_comp (z w : S ⟶ S) :
    conjugate x y (z ≫ w) = conjugate x y z ≫ conjugate x y w := by
  simp only [conjugate, comp_assoc, cancel_pair x y hx]

include hy in
theorem conjugate_id : conjugate x y (𝟙 S) = 𝟙 T := by
  rw [conjugate, id_comp, hy]

/-- The centrality proof compares `z` with the opposite conjugate
`x ≫ u ≫ y` of each element `u` in the target corner. -/
def carry (hy : y ≫ x = 𝟙 T) (z : S.cornerCenter) : T.cornerCenter :=
  ⟨conjugate x y z.val, fun u => by
    have h := congrArg (conjugate x y) (z.property (conjugate y x u))
    simpa only [conjugate, comp_assoc, hy, cancel_pair y x hy, comp_id] using h⟩

/-- Inverse bimodules induce inverse order-preserving maps of centers. -/
def transportCenter (hx : x ≫ y = 𝟙 S) (hy : y ≫ x = 𝟙 T) :
    S.cornerCenter ≃o T.cornerCenter where
  toFun := carry x y hy
  invFun := carry y x hx
  left_inv z := Subtype.ext (unconjugate x y hx z.val)
  right_inv z := Subtype.ext (unconjugate y x hy z.val)
  map_rel_iff' := by
    intro z w
    refine ⟨fun h => ?_, fun h => conjugate_mono x y h⟩
    have e : conjugate y x (conjugate x y z.val) ≤ conjugate y x (conjugate x y w.val) :=
      conjugate_mono y x h
    rwa [unconjugate x y hx, unconjugate x y hx] at e

theorem transportCenter_val (z : S.cornerCenter) :
    (transportCenter x y hx hy z).val.val = x.val * z.val.val * y.val := rfl

@[simp] theorem transportCenter_one : transportCenter x y hx hy 1 = 1 :=
  Subtype.ext (conjugate_id x y hy)

@[simp] theorem transportCenter_mul (z w : S.cornerCenter) :
    transportCenter x y hx hy (z * w) =
      transportCenter x y hx hy z * transportCenter x y hx hy w :=
  Subtype.ext (conjugate_comp x y hx z.val w.val)

/-- The translated endomorphism is the conjugate of the given regular
bimodule map. This definition records its order inverse as well. -/
def transportRegular (hx : x ≫ y = 𝟙 S) (hy : y ≫ x = 𝟙 T) : S.regularEnd ≃o T.regularEnd :=
  (regularOrderIso S).symm.trans ((transportCenter x y hx hy).trans (regularOrderIso T))

theorem transportRegular_apply (F : S.regularEnd) (u : T ⟶ T) :
    (transportRegular x y hx hy F).val u =
      conjugate x y (F.val (conjugate y x u)) := by
  have h : F.val (conjugate y x u) = conjugate y x u ≫ F.val (𝟙 S) :=
    (congrArg F.val (comp_id _)).symm.trans (F.property _ _).2
  change u ≫ conjugate x y (F.val (𝟙 S)) = _
  rw [h, conjugate_comp x y hx, unconjugate y x hy]

@[simp] theorem transportRegular_translate (z : S.cornerCenter) :
    transportRegular x y hx hy (translate z) = translate (transportCenter x y hx hy z) := by
  change translate (transportCenter x y hx hy (atDiagonal (translate z))) = _
  rw [atDiagonal_translate]

@[simp] theorem transportRegular_one : transportRegular x y hx hy 1 = 1 := by
  rw [← translate_one, transportRegular_translate, transportCenter_one, translate_one]

@[simp] theorem transportRegular_mul (F G : S.regularEnd) :
    transportRegular x y hx hy (F * G) =
      transportRegular x y hx hy F * transportRegular x y hx hy G := by
  rw [← translate_atDiagonal F, ← translate_atDiagonal G, ← translate_mul]
  rw [transportRegular_translate, transportCenter_mul, translate_mul,
    transportRegular_translate, transportRegular_translate]

end

/-- Transport along composable inverse pairs is the composite of the
two transports, on each central element. -/
theorem transportCenter_comp (x : S ⟶ T) (y : T ⟶ S)
    (hx : x ≫ y = 𝟙 S) (hy : y ≫ x = 𝟙 T)
    (f : T ⟶ U) (g : U ⟶ T) (hf : f ≫ g = 𝟙 T) (hg : g ≫ f = 𝟙 U)
    (z : S.cornerCenter) :
    transportCenter f g hf hg (transportCenter x y hx hy z) =
      transportCenter (x ≫ f) (g ≫ y)
        (by rw [comp_assoc, cancel_pair f g hf, hx])
        (by rw [comp_assoc, cancel_pair y x hy, hg]) z := by
  apply Subtype.ext
  change conjugate f g (conjugate x y z.val) = conjugate (x ≫ f) (g ≫ y) z.val
  simp only [conjugate, comp_assoc]

/-- A bicategorical Morita equivalence supplies the inverse-pair
equations by antisymmetry of the hom orders. -/
theorem inverse_pair (e : Bicategory.Equivalence S T) :
    e.hom ≫ e.inv = 𝟙 S ∧ e.inv ≫ e.hom = 𝟙 T :=
  ⟨e.unit.to_eq.symm, e.counit.to_eq⟩

end CatLib.TwoCategory.Gray.Ordered.Alg
