/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:05:55 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.TraceTransfer
public import CatLib.TwoCategory.Resolution
public import CatLib.NumberTheory.TotalPositivityQuotient
import CatLib.TwoCategory.Structural.Cover.Connectivity

/-! # Sphericality from sphere ratios

For a circular pivotal surface, a simple summand detects a proportionality
between the two evaluations on its ambient object. The simple sphere ratios
thus form a finite multiplicatively closed set under the hypotheses of Chen's
Theorem B. Total positivity forces each ratio to be one.

To extend equality to arbitrary objects we resolve the identity into the
components of a direct sum. This treats repeated and empty summands uniformly.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray Limits

variable {B : Type*} [Bicategory B] {X Y : B}

section Transfer
variable (k : Type*) [Field k] [∀ X Y : B, Preadditive (X ⟶ Y)]
  [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyLinear k B]
  {J : Type*} [Fintype J] {D : J → B}

include k in
/-- If the target of `f` is a sum, its transfer is the sum of the transfers
of its matrix components `(f ≫ π j) ≫ ι j`. -/
theorem Planar.transfer_sum (P : Planar B) (p : DirectSum D Y) (f : X ⟶ Y)
    (z : 𝟙 X ⟶ 𝟙 X) :
    P.transfer f z = ∑ j, P.transfer ((f ≫ p.π j) ≫ p.ι₀ j) z := by
  let t := P.rightTrace k X Y
  change t.tr f (sourceAction z f) = ∑ j,
    t.tr _ (sourceAction z ((f ≫ p.π j) ≫ p.ι₀ j))
  conv_lhs =>
    rw [← Category.id_comp (sourceAction z f), ← p.resolution_total f,
      Preadditive.sum_comp, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Category.assoc, t.cyclic, ← sourceAction_naturality, Category.assoc,
    p.componentInclusion_projection, Category.comp_id]

include k in
/-- A coupon on the identity of a sum is recovered by transferring to
each summand and back along its inclusion. -/
theorem Compatible.transfer_resolution {P : Planar B} (c : Compatible P)
    (p : DirectSum D Y) (z : 𝟙 Y ⟶ 𝟙 Y) :
    z = ∑ j, P.transfer (p.ι₀ j) (P.transfer (p.π j) z) := by
  have e := P.transfer_sum k p (𝟙 Y) z
  rw [c.transfer_id] at e
  refine e.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [c.transfer_comp, P.transfer_iso (λ_ (p.π j))]

end Transfer

namespace Surface.Circular
variable [Strict B] {G : MonoidStructure B} {S : Surface G} (c : S.Circular)
  (k : Type*) [Field k] [IsAlgClosed k] [∀ X Y : B, Abelian (X ⟶ Y)]
  [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B]
  [SimpleObject G.unit] (lin : TensorLinear k G)

include c

/-- Checking the ratio on simple objects suffices for sphericality.
The two cuts move each summand's contribution to a simple region. -/
theorem spherical_of_simple (dec : HasSimpleDecompositions B)
    (h : ∀ (X : B) [SimpleObject X], S.ratio k lin X = 1) : S.Spherical := by
  intro Y z
  obtain ⟨n,D,s,⟨p⟩⟩ := dec Y
  apply (scalar k G.unit).injective
  change S.F k lin Y z = S.Bval k lin Y z
  rw [S.compatible.transfer_resolution k p z, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  let := s j
  unfold Planar.transfer
  rw [← c.front_cut, ← c.back_cut, S.Bval_eq_ratio, h, one_mul]

/-- The ratios on simple objects have finite range, since equivalent
objects are linked by a nonzero strand. -/
theorem finite_ratios (fin : FiniteSimpleObjects B) :
    (Set.range fun X : {X : B // SimpleObject X} => S.ratio k lin X.val).Finite := by
  obtain ⟨n,D,s,rep⟩ := fin
  apply (Set.finite_range fun i => S.ratio k lin (D i)).subset
  rintro _ ⟨⟨X,hX⟩, rfl⟩
  obtain ⟨i,⟨e⟩⟩ := rep X hX
  let := s i
  exact ⟨i,c.ratio_linked k lin (Condensation.ofEquivalence e).linked⟩

/-- If `B_Y = r F_Y` and the back sphere at `Y` is nonzero, a simple
summand of `Y` realizes the ratio `r`. -/
theorem exists_ratio (dec : HasSimpleDecompositions B) {r : k}
    (h : ∀ z, S.Bval k lin Y z = r * S.F k lin Y z)
    (nz : S.Bval k lin Y (𝟙 _) ≠ 0) :
    ∃ X : {X : B // SimpleObject X}, S.ratio k lin X.val = r := by
  obtain ⟨n,D,s,⟨p⟩⟩ := dec Y
  have e : Linked Y Y := by
    refine ⟨𝟙 Y, fun z => nz ?_⟩
    rw [(IsZero.iff_id_eq_zero _).mp z, map_zero]
  obtain ⟨j,_,hf⟩ := p.some_linked e
  let := s j
  exact ⟨⟨D j, s j⟩, c.ratio_of_map k lin hf h⟩

/-- The ratio on a simple region has finite multiplicative order. For
this step it suffices to control products with that region on the right,
in any characteristic. -/
theorem ratio_isOfFinOrder (dec : HasSimpleDecompositions B) (fin : FiniteSimpleObjects B)
    (X : B) [hX : SimpleObject X]
    (mul : ∀ (Y : B) [SimpleObject Y] (z : 𝟙 (G.obj Y X) ⟶ 𝟙 (G.obj Y X)),
      S.Bval k lin _ z = (S.ratio k lin Y * S.ratio k lin X) * S.F k lin _ z)
    (nz : ∀ (Y : B) [SimpleObject Y], S.Bval k lin (G.obj Y X) (𝟙 _) ≠ 0) :
    IsOfFinOrder (S.ratio k lin X) := by
  have unit : IsUnit (S.ratio k lin X) := by
    apply isUnit_iff_ne_zero.mpr
    intro e
    exact nz X (by rw [mul X, e, zero_mul, zero_mul])
  apply isOfFinOrder_of_mul_mem_finite unit (c.finite_ratios k lin fin) ⟨⟨X,hX⟩,rfl⟩
  rintro _ ⟨⟨Y,hY⟩,rfl⟩
  exact c.exists_ratio k lin dec (mul Y) (nz Y)

/-- Automatic sphericality from positivity on simple regions and the
two closure identities on tensor products of simples. -/
theorem spherical_of_ratio [CharZero k] (dec : HasSimpleDecompositions B)
    (fin : FiniteSimpleObjects B)
    (pos : ∀ (X : B) [SimpleObject X], IsTotallyPositiveAlgebraic (S.ratio k lin X))
    (mul : ∀ (X Y : B) [SimpleObject X] [SimpleObject Y]
      (z : 𝟙 (G.obj X Y) ⟶ 𝟙 (G.obj X Y)),
      S.Bval k lin _ z = (S.ratio k lin X * S.ratio k lin Y) * S.F k lin _ z)
    (nz : ∀ (X Y : B) [SimpleObject X] [SimpleObject Y],
      S.Bval k lin (G.obj X Y) (𝟙 _) ≠ 0) :
    S.Spherical := by
  apply c.spherical_of_simple k lin dec
  intro X _
  exact (pos X).eq_one_of_isOfFinOrder
    (c.ratio_isOfFinOrder k lin dec fin X (fun Y _ => mul Y X) (fun Y _ => nz Y X))

end Surface.Circular
end CatLib.TwoCategory.StateSum
