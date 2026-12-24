/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 10:59:33 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Braiding.Bounds
public import CatLib.TensorCategory.Unitary.PositiveStandard

/-! # Dagger closures on a simple summand

For an orthogonal inclusion the two dual maps need not be adjoints.
Their mixed product is the identity. Positivity of the square of their
difference therefore bounds the sum of their squared lengths from below.
-/

@[expose] public section
noncomputable section
open CategoryTheory Category MonoidalCategory
namespace CatLib.Unitary
open CStarCategory UnitaryMonoidalCategory DualitySolution FusionCenter
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [UnitaryFusionCategory C]
  {X Y Z U : C}

/-- Norm estimate for a pair of maps with identity mixed product. -/
theorem dual_square_bound [Simple U] (f g : U ⟶ Y) (e : f ≫ dagger g = 𝟙 U) :
    ∃ a b : ℝ, 2 ≤ a + b ∧ f ≫ dagger f = (a : ℂ) • 𝟙 U ∧
      g ≫ dagger g = (b : ℂ) • 𝟙 U := by
  obtain ⟨a,_,ha⟩ := simple_square f
  obtain ⟨b,_,hb⟩ := simple_square g
  refine ⟨a,b,?_,ha,hb⟩
  have e' : g ≫ dagger f = 𝟙 U := by
    simpa only [DaggerCategory.dagger_comp,DaggerCategory.dagger_dagger,DaggerCategory.dagger_id]
      using congrArg dagger e
  have sub : dagger (f - g) = dagger f - dagger g := by
    apply add_right_cancel (b := dagger g)
    rw [← dagger_add,sub_add_cancel,sub_add_cancel]
  obtain ⟨r,hr,h⟩ := simple_square (f - g)
  rw [sub,Preadditive.sub_comp,Preadditive.comp_sub,Preadditive.comp_sub,ha,hb,e,e'] at h
  have eq : ((a : ℂ) - 1 - (1 - b)) • 𝟙 U = (r : ℂ) • 𝟙 U := by
    simpa only [sub_smul,one_smul] using h
  have t : a - 1 - (1 - b) = r := by exact_mod_cast smul_left_injective ℂ (id_nonzero U) eq
  linarith

/-- The two maps on duals associated to a coisometry. -/
theorem dual_maps (p : ExactPairing X Y) (q : ExactPairing Z U)
    (s : X ⟶ Z) (hs : dagger s ≫ s = 𝟙 Z) :
    ∃ f g : U ⟶ Y, f ≫ dagger g = 𝟙 U ∧
      p.coevaluation' ≫ s ▷ Y = q.coevaluation' ≫ Z ◁ f ∧
      dagger p.evaluation' ≫ Y ◁ s = dagger q.evaluation' ≫ g ▷ Z := by
  let : HasRightDual X := @HasRightDual.mk _ _ _ X Y p
  let : HasRightDual Z := @HasRightDual.mk _ _ _ Z U q
  refine ⟨sᘁ, dagger ((dagger s)ᘁ), ?_, (coevaluation_comp_rightAdjointMate s).symm, ?_⟩
  · rw [DaggerCategory.dagger_dagger, ← comp_rightAdjointMate, hs, rightAdjointMate_id]
    rfl
  · simpa only [DaggerCategory.dagger_comp,dagger_whiskerLeft,dagger_whiskerRight,
      DaggerCategory.dagger_dagger] using! congrArg dagger (rightAdjointMate_comp_evaluation (dagger s)).symm

/-- Both unnormalized closures take the value `d` on the identity. -/
structure Closures (p : ExactPairing X Y) (d : ℝ) : Prop where
  cup : p.coevaluation' ≫ dagger p.coevaluation' = (d : ℂ) • 𝟙 _
  cap : dagger p.evaluation' ≫ p.evaluation' = (d : ℂ) • 𝟙 _

/-- In a simple summand the two partial closures add up to at least twice
the standard dimension. -/
theorem summand_bound [Simple U] (p : ExactPairing X Y) (q : ExactPairing Z U)
    {d : ℝ} (hd : 0 ≤ d) (h : Closures q d)
    (s : X ⟶ Z) (hs : dagger s ≫ s = 𝟙 Z) :
    ∃ r : ℝ, 2 * d ≤ r ∧
      cupClosure p (s ≫ dagger s) + capClosure p (s ≫ dagger s) = (r : ℂ) • 𝟙 _ := by
  obtain ⟨f,g,e,cup,cap⟩ := dual_maps p q s hs
  obtain ⟨a,b,le,ha,hb⟩ := dual_square_bound f g e
  have l : cupClosure p (s ≫ dagger s) = ((a * d : ℝ) : ℂ) • 𝟙 _ := by
    have t := congrArg dagger cup
    simp only [DaggerCategory.dagger_comp,dagger_whiskerLeft,dagger_whiskerRight] at t
    rw [cupClosure,comp_whiskerRight,Category.assoc,t,← Category.assoc,cup,
      Category.assoc,← whiskerLeft_comp_assoc,ha,MonoidalLinear.whiskerLeft_smul,
      whiskerLeft_id,Linear.smul_comp,id_comp,Linear.comp_smul,h.cup,smul_smul,Complex.ofReal_mul]
  have r : capClosure p (s ≫ dagger s) = ((b * d : ℝ) : ℂ) • 𝟙 _ := by
    have t := congrArg dagger cap
    simp only [DaggerCategory.dagger_comp,dagger_whiskerLeft,dagger_whiskerRight,
      DaggerCategory.dagger_dagger] at t
    rw [capClosure,whiskerLeft_comp,Category.assoc,t,← Category.assoc,cap,
      Category.assoc,← comp_whiskerRight_assoc,hb,MonoidalLinear.smul_whiskerRight,
      id_whiskerRight,Linear.smul_comp,id_comp,Linear.comp_smul,h.cap,smul_smul,Complex.ofReal_mul]
  refine ⟨a*d+b*d, by rw [← add_mul]; exact mul_le_mul_of_nonneg_right le hd, ?_⟩
  rw [l,r,← add_smul,Complex.ofReal_add]

/-- An upper bound for the sum of the standard dimensions in any orthogonal
decomposition, in terms of the closures of the whole object. -/
theorem sum_le_closure {ι : Type*} [Fintype ι] {S V : ι → C} [∀ i, Simple (V i)]
    {p : ExactPairing X Y} {D : ℝ} (hp : Closures p D)
    (q : ∀ i, ExactPairing (S i) (V i)) (d : ι → ℝ)
    (hd : ∀ i, 0 ≤ d i) (h : ∀ i, Closures (q i) (d i))
    (s : ∀ i, X ⟶ S i) (hs : ∀ i, dagger (s i) ≫ s i = 𝟙 _)
    (total : ∑ i, s i ≫ dagger (s i) = 𝟙 X) : ∑ i, d i ≤ D := by
  choose r ge hr using fun i => summand_bound p (q i) (hd i) (h i) (s i) (hs i)
  have t := congrArg (fun f => cupClosure p f + capClosure p f) total
  simp only [cupClosure,capClosure,sum_whiskerRight,
    whiskerLeft_sum,Preadditive.sum_comp,Preadditive.comp_sum,
    id_whiskerRight,whiskerLeft_id,id_comp,hp.cup,hp.cap,← Finset.sum_add_distrib] at t
  have sum : (∑ i, (r i : ℂ)) • 𝟙 (𝟙_ C) = ((D : ℂ) + D) • 𝟙 _ := by
    rw [Finset.sum_smul,add_smul]
    simp_rw [← hr]
    exact t
  let := RingCategory.simpleUnit (C := C) ℂ
  have e : ∑ i, r i = D + D := by exact_mod_cast smul_left_injective ℂ (id_nonzero (𝟙_ C)) sum
  have l := Finset.sum_le_sum (s := Finset.univ) fun i _ => ge i
  rw [← Finset.mul_sum,e] at l
  linarith

set_option maxHeartbeats 800000

/-- The adjoint cup for the tensor pairing is the cap for the reversed
tensor of the adjoint pairings. -/
theorem tensor_cup_dagger [p : ExactPairing X Y] [q : ExactPairing Z U] :
    dagger (η_ (X ⊗ Z) (U ⊗ Y)) =
      @ExactPairing.evaluation' _ _ _ (U ⊗ Y) (X ⊗ Z)
        (@ExactPairing.tensor _ _ _ U Y Z X (adjoint q) (adjoint p)) := by
  have cup : η_ (X ⊗ Z) (U ⊗ Y) = p.coevaluation' ≫ (ρ_ X).inv ▷ Y ≫
      (X ◁ q.coevaluation') ▷ Y ≫ (α_ X (Z ⊗ U) Y).hom ≫
      X ◁ (α_ Z U Y).hom ≫ (α_ X Z (U ⊗ Y)).inv := by
    rw [ExactPairing.tensor_coevaluation]
    monoidal
  rw [cup]
  simp only [DaggerCategory.dagger_comp,dagger_whiskerLeft,dagger_whiskerRight,
    show dagger (ρ_ X).inv = (ρ_ X).hom from (rightUnitor_unitary X).symm,
    show dagger (α_ X (Z ⊗ U) Y).hom = _ from associator_unitary _ _ _,
    show dagger (α_ Z U Y).hom = _ from associator_unitary _ _ _,
    show dagger (α_ X Z (U ⊗ Y)).inv = (α_ X Z (U ⊗ Y)).hom from (associator_unitary _ _ _).symm]
  change _ = 𝟙 _ ⊗≫ X ◁ (dagger q.coevaluation' ▷ Y) ⊗≫ dagger p.coevaluation'
  monoidal

/-- Tensor products multiply the two common closure values. -/
theorem Closures.tensor {p : ExactPairing X Y} {q : ExactPairing Z U}
    {a b : ℝ} (hp : Closures p a) (hq : Closures q b) :
    Closures (@ExactPairing.tensor _ _ _ X Z Y U p q) (a*b) := by
  let P := @ExactPairing.tensor _ _ _ X Z Y U p q
  let Q := @ExactPairing.tensor _ _ _ U Y Z X (adjoint q) (adjoint p)
  have cup : dagger P.coevaluation' = Q.evaluation' :=
    tensor_cup_dagger (p := p) (q := q)
  have cap : dagger Q.coevaluation' = P.evaluation' := by
    have t := tensor_cup_dagger (p := adjoint q) (q := adjoint p)
    change dagger Q.coevaluation' =
      𝟙 _ ⊗≫ U ◁ (dagger (dagger p.evaluation') ▷ Z) ⊗≫ dagger (dagger q.evaluation') at t
    rw [DaggerCategory.dagger_dagger,DaggerCategory.dagger_dagger] at t
    exact t
  constructor
  · change P.coevaluation' ≫ dagger P.coevaluation' = _
    rw [cup, ← pairingTrace_eq_iff, Complex.ofReal_mul]
    exact (pairingTrace_tensor ℂ (a := p) (b := adjoint p) (c := q) (d := adjoint q)).trans
      (congrArg₂ (· * ·) ((pairingTrace_eq_iff _ _ _ _).mpr hp.cup)
        ((pairingTrace_eq_iff _ _ _ _).mpr hq.cup))
  · change dagger P.evaluation' ≫ P.evaluation' = _
    have u : dagger P.evaluation' = Q.coevaluation' := by
      rw [← cap,DaggerCategory.dagger_dagger]
    rw [u, ← pairingTrace_eq_iff, mul_comm, Complex.ofReal_mul]
    exact (pairingTrace_tensor ℂ (a := adjoint q) (b := q) (c := adjoint p) (d := p)).trans
      (congrArg₂ (· * ·) ((pairingTrace_eq_iff _ _ _ _).mpr hq.cap)
        ((pairingTrace_eq_iff _ _ _ _).mpr hp.cap))

end CatLib.Unitary
