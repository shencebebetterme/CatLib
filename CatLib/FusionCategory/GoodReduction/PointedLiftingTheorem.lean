/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:11:11 +08:00
-/
module

public import CatLib.FusionCategory.GoodReduction.IntegralGauge
public import CatLib.FusionCategory.Pointed.CategoricalDimension

/-! # EGNO 9.16.1 for arbitrary split pointed fusion categories

The intrinsic dimension condition is precisely invertibility of the
group order. The theorem provides an integral tensor category, identifies
the special fiber, and proves uniqueness over the base for fixed simple
labels. PointedForm.equivalent_fibers also compares arbitrary choices
of labels over every field fiber.
-/

@[expose] public section
noncomputable section
namespace CatLib.PointedFusionCategory
open CategoryTheory MonoidalCategory IsLocalRing FusionCenter
universe u v
variable {R k : Type u} [CommRing R] [IsLocalRing R] [HenselianRing R (maximalIdeal R)]
    [Field k] {C : Type v} [Category.{u} C] [PointedFusionCategory k C]
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

/-- Lift a pointed fusion category of nonzero dimension over its
specified residue field, with no algebraic closure assumption. -/
theorem exists_henselian_lift (f : R →+* k) (surj : Function.Surjective f)
    (split : IsSplit k C) (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (dim : categoricalDimOfIso k s ≠ 0) :
    ∃ (G : Type u) (_ : Group G) (_ : Fintype G) (A : PointedForm R G) (e : A.Fiber f ≌ C),
      e.functor.Linear k ∧ Nonempty e.functor.Monoidal ∧ (Fintype.card G : k) ≠ 0 ∧
      ∀ B : PointedForm R G, B.map f = A.map f →
        ∃ t : A.Modules ≌ B.Modules, t.functor.Linear R ∧ Nonempty t.functor.Monoidal := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
  let pt := (inferInstance : PointedTensorCategory k C).pointed
  let : Finite (Skeleton C)ˣ := Finite.of_equiv _ (simpleClassEquivTensorUnits pt)
  let G := Shrink.{u} (Skeleton C)ˣ
  let g : G ≃* (Skeleton C)ˣ := { (equivShrink _).symm with map_mul' := equivShrink_symm_mul }
  let : Finite G := Finite.of_equiv _ g.symm.toEquiv
  let := Fintype.ofFinite G
  have order : (Fintype.card G : k) ≠ 0 := by
    rw [categoricalDimOfIso_of_pointed pt,← Nat.card_congr g.toEquiv,Nat.card_eq_fintype_card] at dim
    exact dim
  obtain ⟨e,lin,⟨unit⟩,⟨tensor⟩⟩ := gradedPresentationOn k split g
  obtain ⟨ω,hω,E,l,m⟩ := reconstructOn k e unit tensor
  let D : PointedForm k G := ⟨ω,hω⟩
  obtain ⟨A,red,unique⟩ := PointedForm.exists_unique_lift f surj order D
  have equiv : ∃ t : A.Fiber f ≌ C, t.functor.Linear k ∧ Nonempty t.functor.Monoidal := by
    let target (P : PointedForm k G) :=
      ∃ t : TwistedGradedVec P.associator P.pentagon ≌ C,
        t.functor.Linear k ∧ Nonempty t.functor.Monoidal
    exact (congrArg target red).mpr (show target D from ⟨E,l,m⟩)
  obtain ⟨t,lt,mt⟩ := equiv
  exact ⟨G,inferInstance,inferInstance,A,t,lt,mt,order,fun B h => unique B (h.trans red)⟩

end CatLib.PointedFusionCategory
