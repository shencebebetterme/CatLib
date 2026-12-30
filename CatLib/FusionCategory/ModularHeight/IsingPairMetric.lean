/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:17:53 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.CyclicEquivalence
public import CatLib.FusionCategory.ModularHeight.IsingPairLabels

/-! # Recognizing the cyclic order-four quotient by a positive twist -/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory FusionCenter Limits AbelianThreeCocycle
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
set_option maxHeartbeats 1600000

section
open CyclicMetric

/-- A quadratic generator of scalar ζ⁻² in a group of order four supplies
the required isometry from the explicit negative cyclic form. -/
theorem isometry_four {U : Type*} [CommGroup U] [Finite U] (q : PreMetricForm ℂ U)
    (u : U) (hu : (q.q u : ℂ) = (Ising.ζ ^ 2)⁻¹) (card : Nat.card U = 4) :
    ∃ f : G 1 ≃* U, ∀ a, q.q (f a) = (form 1).q a := by
  let Q : quadraticForms U ℂˣ := ⟨q.q,q.inv,q.polar_mul⟩
  have neq : u ^ 2 ≠ 1 := by
    intro h
    have p : q.q (u ^ 2) = q.q u ^ (2*2 : ℕ) := quadratic_pow Q u _
    rw [h, show q.q 1 = 1 from quadratic_one Q] at p
    have z := congrArg Units.val p
    rw [Units.val_one, Units.val_pow_eq_pow_val, hu, inv_pow, show 2 * 2 = 4 from rfl,
      fourth_twist, inv_neg, inv_one] at z
    norm_num at z
  have ord : orderOf u = 4 := by
    have hd := orderOf_dvd_natCard u
    rw [card] at hd
    have hn : ¬ orderOf u ∣ 2 := mt orderOf_dvd_iff_pow_eq_one.mp neq
    have h₁ := Nat.le_of_dvd (by decide) hd
    interval_cases orderOf u <;> simp_all
  let f : G 1 →* U := MonoidHom.mk' (fun a => u ^ rep 1 a) (by
    intro a b
    have p : rep 1 (a*b) = (rep 1 a + rep 1 b) % 4 := ZMod.val_add _ _
    rw [p, ← pow_add]
    have h := pow_mod_orderOf u (rep 1 a + rep 1 b)
    rw [ord] at h
    exact h)
  have inj : Function.Injective f := by
    intro a b h
    have p (x : G 1) : rep 1 x < orderOf u := by
      rw [ord]
      exact ZMod.val_lt x.toAdd
    have eq := pow_injOn_Iio_orderOf (p a) (p b) h
    exact (degree_rep 1 a).symm.trans ((congrArg (degree 1) eq).trans (degree_rep 1 b))
  have size : Nat.card (G 1) = Nat.card U := by
    rw [card, ← Nat.card_congr (Multiplicative.ofAdd : ZMod (modulus 1) ≃ G 1),
      Nat.card_eq_fintype_card, ZMod.card]
    rfl
  let := Fintype.ofFinite U
  refine ⟨MulEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj, by simpa only [Nat.card_eq_fintype_card] using size⟩), ?_⟩
  intro a
  have p : q.q (u ^ rep 1 a) = q.q u ^ (rep 1 a * rep 1 a) := quadratic_pow Q u _
  have h : label 1 (rep 1 a) = a := by rw [label, one_mul, degree_rep]
  change q.q (u ^ rep 1 a) = _
  rw [p]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, hu, ← twist_label 1 (rep 1 a), h]

end

abbrev ReverseCyclic (X : Witt.Model ℂ) :=
  Nonempty (LinearBraidedEquivalence ℂ X.reverse.C (CyclicMetric.Ambient 1))

section
open PointedBraiding
variable {X : Witt.Model ℂ}

/-- On reversing the braiding, a positive twist of ζ² becomes a self-crossing of ζ⁻². -/
theorem reverse_cyclic (r : RibbonStructure X.C) (hr : PositiveRibbon r)
    (pt : IsPointedTensorCategory (C := X.C)) (e : Fin 4 ≃ SimpleClass X.C)
    (ht : ∀ i, r.θ.hom.app (e i).rep = fourTwist i • 𝟙 (e i).rep) :
    Nonempty (LinearBraidedEquivalence ℂ X.reverse.C (CyclicMetric.Ambient 1)) := by
  let := FusionCategory.simpleUnit (C := X.C) ℂ
  let i := e 1
  let x := i.rep
  let inv := pt x (by dsimp [x]; infer_instance)
  let u := ((isTensorInvertible_iff_isUnit x).mp inv).unit
  have h : twistScalar ℂ r i = Ising.ζ ^ 2 :=
    smul_left_injective ℂ (id_nonzero i.rep)
      ((twistScalar_smul_id ℂ r i).trans (ht 1))
  have b : (β_ x x).hom = (Ising.ζ ^ 2) • 𝟙 _ := by
    rw [hr.self_braiding_eq_twist i (fusionFPDim_rep_of_invertible ℂ i inv), h]
  have t : (β_ x x).inv = (Ising.ζ ^ 2)⁻¹ • 𝟙 _ := by
    apply (cancel_epi (β_ x x).hom).mp
    rw [Iso.hom_inv_id, b, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      smul_inv_smul₀ (show Ising.ζ ^ 2 ≠ 0 from pow_ne_zero _ (Complex.exp_ne_zero _))]
  have card : Nat.card (Skeleton X.C)ˣ = 4 :=
    (Nat.card_congr (e.trans (simpleClassEquivTensorUnits pt))).symm.trans (Nat.card_fin _)
  let := reverseBraiding X.C
  let := PointedFusionCategory.ofExisting ℂ X.C pt
  let := finiteUnits ℂ X.C
  let xiso : x ≅ PointedBraiding.rep u := (fromSkeletonToSkeletonIso _).symm
  have ne : 𝟙 (x ⊗ x) ≠ 0 := by
    let := (inv.tensor inv).simple
    exact id_nonzero _
  have q : ((fusionForm ℂ X.C).q u : ℂ) = (Ising.ζ ^ 2)⁻¹ :=
    smul_left_injective ℂ ne ((self_spec_of_iso (hasScalarEnd_unit ℂ (C := X.C)) xiso).symm.trans t)
  obtain ⟨f,hf⟩ := isometry_four (fusionForm ℂ X.C) u q card
  exact CyclicMetric.equivalent_of_form (CyclicMetric.cocycle 1) f hf

end

namespace PairData
variable {Z : Witt.Model ℂ} (P : PairData Z)
attribute [local instance] algebra commutative fusion rigid

/-- The category obtained by condensing the diagonal fermions is positive cyclic. -/
theorem equivalent : ReverseCyclic P.Q :=
  reverse_cyclic (X := P.Q) P.localRibbon P.local_positive P.labels.1
    P.labels.2.choose P.labels.2.choose_spec.2

end PairData
end CatLib.ModularHeight
