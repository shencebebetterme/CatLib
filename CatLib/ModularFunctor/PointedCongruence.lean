/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:13:29 +08:00
-/
module

public import CatLib.ModularFunctor.PointedRefinement
public import CatLib.ModularFunctor.MetricSurgery
public import CatLib.LinearAlgebra.IntegralForm.Signature
public import CatLib.Models.GradedVec.Twist.MetricLabels

/-! # Change of basis for graded pointed surgery

With pre-metric labels, a fixed-degree categorical sum is a quadratic
sum on those labels. The normalized scalar in that degree is preserved
by integral congruence with the meridian values transformed by the
same matrix.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor.GradedSurgery
open CategoryTheory MonoidalCategory FusionCenter Matrix
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k L G ι κ : Type*} [Field k] [IsAlgClosed k]
    [CommGroup L] [Fintype L] [CommGroup G] {C : Type*} [Category* C]
    [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
    (r : RibbonStructure C) (γ : FusionGrading k C G)
    (q : PreMetricForm k L) (e : L ≃ SimpleClass C) (d : L →* G)
    (he : ∀ l, γ.degree (e l) = d l)
    (hmul : ∀ x y, Nonempty ((e x).rep ⊗ (e y).rep ≅ (e (x * y)).rep))
    (hd : ∀ l, ribbonSimpleDimensionOver k r (e l) = 1)
    (ht : ∀ l, twistScalar k r (e l) = (q.q l : k))
    [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]

include he hmul hd ht

/-- The equality is valid separately on each fibre of the degree assignment. -/
theorem pointedSector_of_labels (A : Matrix ι ι ℤ) (y : ι → G) :
    pointedSector r γ A y = q.colourSector d A y := by
  have hs (l j : L) : r.sMatrix k (e l) (e j) = q.pointedS l j :=
    congrFun (congrFun (sMatrix_eq_of_pointed_labels r e q hmul hd ht) l) j
  symm
  unfold pointedSector PreMetricForm.colourSector sector
  refine Fintype.sum_equiv ((Equiv.refl ι).arrowCongr e) _ _ fun x => ?_
  have h : γ.degree ∘ (((Equiv.refl ι).arrowCongr e) x) = d ∘ x := by
    funext i
    exact he (x i)
  simp only [h]
  simp only [colourWeight, rowWeight, Equiv.arrowCongr_apply, Equiv.refl_symm,
    Equiv.refl_apply, Function.comp_apply, ht, hs]

theorem surgerySector_congruence (hm : r.IsModular k) (D : kˣ)
    {A : Matrix ι ι ℤ} (ha : A.IsSymm) {P : Matrix ι κ ℤ} {Q : Matrix κ ι ℤ}
    (hp : P * Q = 1) (hq : Q * P = 1) (y : κ → G) :
    surgerySector r hm γ D (Pᵀ * A * P) y = surgerySector r hm γ D A (P.powerMap y) := by
  have h : A.Congruent (Pᵀ * A * P) := ⟨P,Q,hp,hq,rfl⟩
  obtain ⟨a,_⟩ := h.exists_equiv
  unfold surgerySector
  rw [h.signature_eq ha, Fintype.card_congr a, pointedSector_of_labels r γ q e d he hmul hd ht,
    pointedSector_of_labels r γ q e d he hmul hd ht, q.colourSector_congruence d ha hp hq]

end CatLib.ModularFunctor.GradedSurgery
