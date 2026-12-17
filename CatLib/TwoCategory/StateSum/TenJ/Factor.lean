/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:00:31 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.Gram
public import CatLib.TwoCategory.StateSum.Pivotal.Circular
public import CatLib.TwoCategory.StateSum.TenJ.Bubble

/-! # Factoring a strand through a family of objects

Douglas–Reutter, Appendix B. First sum over the incoming simple
1-morphism. Adjunction replaces the multiplicities in this sum by
those of a single composite. The remaining sum is a precomposition
sum for the dual strand.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}
    (S : Surface G) (k : Type*) [Field k] [IsAlgClosed k]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [LocallyFiniteSemisimple k B] [SimpleObject G.unit] (lin : TensorLinear k G)
    {A D U : B}

namespace Surface

/-- The inner sum of Corollary B.6, with the outgoing strand `g` fixed. -/
theorem sum_incoming [Fintype (SimpleClass (A ⟶ U))] (f : A ⟶ D) (g : U ⟶ D) :
    ∑ h : SimpleClass (A ⟶ U), (Module.finrank k ((h.rep ≫ g) ⟶ f) : k) * S.dim k lin h.rep =
      S.dim k lin (f ≫ (S.planar.dual g).star) := by
  simp_rw [(postcompHomLinearEquiv k (S.planar.dual g).out _ f).finrank_eq]
  exact S.dim_additive k lin _

/-- Closing a composite in the reverse direction gives the adjoint
composite up to the planar comparison. -/
theorem dual_composite (f : A ⟶ D) (g : U ⟶ D) :
    S.dim k lin (f ≫ (S.planar.dual g).star) =
      S.dim k lin (S.planar.dual (g ≫ (S.planar.dual f).star)).star := by
  let e : (S.planar.dual (g ≫ (S.planar.dual f).star)).star ≅
      f ≫ (S.planar.dual g).star :=
    (S.compatible.comp g (S.planar.dual f).star).iso ≪≫
      whiskerRightIso (S.compatible.flip f).iso (S.planar.dual g).star
  exact (S.planar.dimension_iso k lin (S.positive A) e).symm

end Surface

/-- A skeletal intermediate object and two simple strands meeting there. -/
abbrev Factor {I : Type*} (X : I → B) (A D : B) :=
  Σ i, SimpleClass (X i ⟶ D) × SimpleClass (A ⟶ X i)

namespace Factor
variable {I : Type*} {X : I → B}

/-- The composite on the two sides of an intermediate object. -/
def composite (p : Factor X A D) : A ⟶ D := p.2.2.rep ≫ p.2.1.rep

/-- The coefficient of a factorization, given the inverse object weight `w`. -/
def coefficient (w : I → k) (p : Factor X A D) : k :=
  w p.1 * S.dim k lin p.2.1.rep * S.dim k lin p.2.2.rep

variable [Fintype I] (X : I → B) (w : I → k)
    [∀ i, Fintype (SimpleClass (X i ⟶ D))] [∀ i, Fintype (SimpleClass (A ⟶ X i))]

/-- Summing through an arbitrary weighted family of objects reduces
the factorization count to a single sum over outgoing strands. -/
theorem sum_composite (f : A ⟶ D) :
    ∑ p : Factor X A D, coefficient S k lin w p *
      (Module.finrank k (p.composite ⟶ f) : k) =
    ∑ i, (∑ g : SimpleClass (X i ⟶ D), S.dim k lin g.rep *
      S.dim k lin (f ≫ (S.planar.dual g.rep).star)) * w i := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← S.sum_incoming k lin f g.rep, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  unfold composite coefficient
  dsimp
  ring

end Factor
end CatLib.TwoCategory.StateSum
