/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:40:35 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.DoubleGauss
public import CatLib.RepresentationTheory.DoubleTransport
import CatLib.FusionCategory.Indicators.WindingArithmetic
import Mathlib.Tactic.Group

/-! # Transporter entries for the untwisted double of an arbitrary finite group -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedDouble

open CategoryTheory FusionCenter TwistedGradedVec RepresentationTheory
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid fusionCategory_center
set_option backward.isDefEq.respectTransparency false

variable {G : Type} [Group G] {g : G}
local notation "Z" a => Subgroup.centralizer ({a} : Set G)

section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
    (P : ProjectiveRightAction (centralizerMultiplier (fun _ _ _ : G => (1 : ℂˣ)) g) V)

private theorem comp (x y : (Z g)) (v : V) : P.act y (P.act x v) = P.act (x*y) v := by
  simpa [centralizerMultiplier, doubleTheta] using P.comp x y v

/-- Ordinary character of the centralizer fiber, extended by zero. -/
def fiberCharacter (b : G) : ℂ :=
  if hb : b ∈ (Z g) then LinearMap.trace ℂ V (P.act ⟨b,hb⟩).toLinearMap else 0

private theorem transport_trace {x y : (Z g)} (t : (Z g)) (ht : x*t = t*y) :
    LinearMap.trace ℂ V (P.act x).toLinearMap =
    LinearMap.trace ℂ V (P.act y).toLinearMap := by
  apply trace_of_intertwiner (P.act t)
  intro v
  exact (comp P x t v).trans ((congrArg (fun a => P.act a v) ht).trans (comp P t y v).symm)

variable [Fintype G] [FiniteDimensional ℂ V]
private theorem inverse_trace (x : (Z g)) :
    conj (LinearMap.trace ℂ V (P.act x).toLinearMap) =
      LinearMap.trace ℂ V (P.act x⁻¹).toLinearMap := by
  let N := Fintype.card (↥(Z g))
  let T := (P.act x).toLinearMap
  have pw (m : ℕ) : T^m = (P.act (x^m)).toLinearMap := by
    induction m with
    | zero =>
      rw [pow_zero, pow_zero]
      exact LinearMap.ext fun v => (P.one v).symm
    | succ m ih =>
      rw [pow_succ', ih, pow_succ]
      exact LinearMap.ext (comp P (x^m) x)
  have per : T^N = 1 := by
    rw [pw, pow_card_eq_one]
    exact LinearMap.ext P.one
  have hn : 1 + (N-1) = N := by have : 0 < N := Fintype.card_pos; omega
  have ex : x^(N-1) = x⁻¹ := by
    apply mul_left_cancel (a := x)
    rw [mul_inv_cancel, ← pow_succ', show N-1+1=N by omega, pow_card_eq_one]
  have ht := finite_order_trace_conj T per hn
  rw [pow_one, pw, ex] at ht
  exact ht

/-- Conjugating a commuting pair back to its class representative removes
the choice of section. Reversing orientation inverts the centralizer argument. -/
theorem induced_oriented (s : ConjugacySection g) (x b : G) :
    conj (s.inducedCharacter P (MulAut.conj x g) (MulAut.conj x b)) =
    if Commute g b then fiberCharacter P b⁻¹ else 0 := by
  have ha : IsConj g (MulAut.conj x g) := isConj_iff.mpr ⟨x, rfl⟩
  have eq : MulAut.conj x g * MulAut.conj x b = MulAut.conj x b * MulAut.conj x g ↔
      Commute g b := by rw [← map_mul, ← map_mul, (MulAut.conj x).injective.eq_iff, commute_iff_eq]
  unfold ConjugacySection.inducedCharacter
  by_cases hb : Commute g b
  · rw [dite_eq_left (eq.mpr hb), dite_eq_left ha, ite_eq_left hb]
    have mem : b ∈ (Z g) := Subgroup.mem_centralizer_singleton_iff.mpr hb.symm.eq
    let u : (Z g) := ⟨b, mem⟩
    let t : (Z g) := ⟨s.rep (MulAut.conj x g) * x, Subgroup.mem_centralizer_singleton_iff.mpr (by
      rw [← mul_assoc g, s.arrow _ ha, MulAut.conj_apply]
      group)⟩
    have e : s.residue ha (eq.mpr hb) * t = t * u := by
      apply Subtype.ext
      change _ * (s.rep _ * x) = (s.rep _ * x) * b
      rw [← mul_assoc, s.residue_spec, MulAut.conj_apply x b]
      group
    rw [transport_trace P t e]
    simp only [ConjugacySection.weight, doubleTheta, mul_one, div_one, Units.val_one, one_mul]
    rw [inverse_trace, fiberCharacter, dite_eq_left ((Z g).inv_mem mem)]
    rfl
  · rw [dite_eq_right (mt eq.mp hb), ite_eq_right hb, map_zero]

end

section Dual
variable (Q : ProjectiveIrrep (centralizerMultiplier (fun _ _ _ : G => (1 : ℂˣ)) g))

/-- Inverse in the common centralizer. -/
def back (x : Z (g⁻¹)) : Z g := ⟨x.val⁻¹, by
  have hx : Commute x.val g⁻¹ := Subgroup.mem_centralizer_singleton_iff.mp x.property
  exact Subgroup.mem_centralizer_singleton_iff.mpr (by simpa using hx.inv_left.inv_right.eq)⟩

/-- Contragredient of the centralizer representation, now over the inverse flux. -/
def dualAction : ProjectiveRightAction (centralizerMultiplier (fun _ _ _ : G => (1 : ℂˣ)) (g⁻¹))
    (Module.Dual ℂ Q.space) where
  act x := (Q.action.act (back x)).dualMap
  one f := by
    ext v
    change f (Q.action.act (back 1) v) = _
    rw [show back (1 : Z (g⁻¹)) = 1 by ext; simp [back], Q.action.one]
  comp x y f := by
    have he : back y * back x = back (x*y) := by ext; simp [back]
    have hu : (centralizerMultiplier (fun _ _ _ : G => (1 : ℂˣ)) (g⁻¹) x y : ℂ) = 1 := by
      simp [centralizerMultiplier, doubleTheta]
    rw [hu, one_smul]
    ext v
    change f (Q.action.act (back x) (Q.action.act (back y) v)) = f (Q.action.act (back (x*y)) v)
    rw [comp, he]

/-- The annihilator of an invariant subspace of the dual is invariant in
the original fiber, so the contragredient is irreducible. -/
theorem dualAction_irreducible : (dualAction Q).Irreducible := by
  let := Q.irreducible.1
  refine ⟨inferInstance, ?_⟩
  intro U hu
  have st (x : Z g) (v : Q.space) (hv : v ∈ U.dualCoannihilator) :
      Q.action.act x v ∈ U.dualCoannihilator := by
    let y : Z (g⁻¹) := ⟨x.val⁻¹, by
      have hx : Commute x.val g := Subgroup.mem_centralizer_singleton_iff.mp x.property
      exact Subgroup.mem_centralizer_singleton_iff.mpr hx.inv_left.inv_right.eq⟩
    rw [Submodule.mem_dualCoannihilator] at hv ⊢
    intro f hf
    have h := hv _ (hu y f hf)
    change f (Q.action.act (back y) v) = 0 at h
    rwa [show back y = x by ext; simp [back,y]] at h
  have d : U.dualCoannihilator.dualAnnihilator = U :=
    Subspace.dualCoannihilator_dualAnnihilator_eq
  rcases Q.irreducible.2 U.dualCoannihilator st with h|h
  · right
    rw [← d, h, Submodule.dualAnnihilator_bot]
  · left
    rw [← d, h, Submodule.dualAnnihilator_top]

/-- On representatives this is the inverse class with the dual fiber. -/
def dualFiber : ProjectiveIrrep (centralizerMultiplier (fun _ _ _ : G => (1 : ℂˣ)) (g⁻¹)) where
  space := FGModuleCat.of ℂ (Module.Dual ℂ Q.space)
  action := dualAction Q
  irreducible := dualAction_irreducible Q

private theorem dual_value (x : Z (g⁻¹)) :
    LinearMap.trace ℂ _ ((dualFiber Q).action.act x).toLinearMap =
      LinearMap.trace ℂ _ (Q.action.act (back x)).toLinearMap :=
  LinearMap.trace_transpose' (Q.action.act (back x)).toLinearMap


variable [Fintype G]

omit [Fintype G] in
private theorem off_orbit (s : ConjugacySection g) (a b : G) (ha : ¬ IsConj g a) :
    s.inducedCharacter Q.action a b = 0 := by
  unfold ConjugacySection.inducedCharacter
  split <;> rfl

private theorem conjugate_value (s : ConjugacySection g) (a b : G) :
    s.inducedCharacter Q.action a b⁻¹ = conj (s.inducedCharacter Q.action a b) := by
  unfold ConjugacySection.inducedCharacter
  by_cases h : a*b = b*a
  · have hb : a*b⁻¹ = b⁻¹*a := (show Commute a b from h).inv_right.eq
    rw [dite_eq_left hb, dite_eq_left h]
    split
    · rename_i ha
      have e : s.residue ha hb = (s.residue ha h)⁻¹ := by
        apply Subtype.ext
        simp [ConjugacySection.residue, mul_assoc]
      simp only [ConjugacySection.weight, doubleTheta, mul_one, div_one, Units.val_one, one_mul]
      rw [inverse_trace, e]
    · exact (map_zero _).symm
  · have hb : ¬ a*b⁻¹ = b⁻¹*a := mt (fun h' => Commute.inv_right_iff.mp h') h
    rw [dite_eq_right hb, dite_eq_right h, map_zero]

/-- Taking the inverse class and the dual centralizer representation
inverts both entries of the flux character, independently of the sections. -/
theorem dual_inducedCharacter (s : ConjugacySection g) (t : ConjugacySection g⁻¹) (a b : G) :
    t.inducedCharacter (dualFiber Q).action a b = s.inducedCharacter Q.action a⁻¹ b⁻¹ := by
  by_cases ha : IsConj g⁻¹ a
  · obtain ⟨x, hx⟩ := isConj_iff.mp ha
    change MulAut.conj x g⁻¹ = a at hx
    subst a
    obtain ⟨y, rfl⟩ := (MulAut.conj x).surjective b
    apply (starRingEnd ℂ).injective
    rw [induced_oriented, ← map_inv, ← map_inv, inv_inv, induced_oriented,
      Commute.inv_left_iff, Commute.inv_right_iff, inv_inv]
    split
    · rename_i hy
      have hy' : y ∈ Z g := Subgroup.mem_centralizer_singleton_iff.mpr hy.symm.eq
      have hi : y⁻¹ ∈ Z (g⁻¹) := Subgroup.mem_centralizer_singleton_iff.mpr hy.symm.inv_inv.eq
      rw [fiberCharacter, fiberCharacter, dite_eq_left hi, dite_eq_left hy', dual_value]
      have e : back (g := g) ⟨y⁻¹,hi⟩ = ⟨y,hy'⟩ := by ext; exact inv_inv _
      rw [e]
    · rfl
  · have no : ¬ IsConj g a⁻¹ := by
      intro h
      obtain ⟨x, e⟩ := isConj_iff.mp h
      exact ha (isConj_iff.mpr ⟨x, by rw [← conj_inv, e, inv_inv]⟩)
    rw [off_orbit _ _ _ _ ha, off_orbit _ _ _ _ no]

end Dual

variable [Fintype G] (h : IsAssociatorCocycle (fun _ _ _ : G => (1 : ℂˣ))) (n : IsNormalizedAssociator (fun _ _ _ : G => (1 : ℂˣ)))
    [Fintype (SimpleClass (Center (TwistedGradedVec (fun _ _ _ : G => (1 : ℂˣ)) h)))]

/-- BK (3.2.9), with both centralizer denominators and the inverse
arguments, for the categorical Hopf-link matrix on the actual simple labels. -/
theorem orientedS_transport (i j : SimpleLabel (fun _ _ _ : G => (1 : ℂˣ))) :
    hopfLinkMatrix ℂ (centerRibbon h) (centerClassification h n i)
      (centerClassification h n j) / Fintype.card G =
    doubleCharacterEntry (classRep i.1) (classRep j.1)
      (fiberCharacter i.2.out.action) (fiberCharacter j.2.out.action) := by
  rw [orientedS_label, labelS, map_div₀, map_natCast, map_sum]
  simp only [map_sum, map_mul]
  refine doubleCharacterEntry_of_flux _ _ _ _ (fun a b => conj (labelCharacter i a b))
    (fun a b => conj (labelCharacter j a b)) ?_ ?_ (induced_oriented _ _) (induced_oriented _ _)
  · intro a b ha
    unfold labelCharacter ConjugacySection.inducedCharacter
    split <;> exact map_zero _
  · intro a b ha
    unfold labelCharacter ConjugacySection.inducedCharacter
    split <;> exact map_zero _


/-- Induce from any flux, without replacing it by the fixed representative
of its conjugacy class. This allows literal inversion of the flux. -/
def fluxClass (Q : ProjectiveIrrep (centralizerMultiplier (fun _ _ _ : G => (1 : ℂˣ)) g)) :
    SimpleClass (Center (TwistedGradedVec (fun _ _ _ : G => (1 : ℂˣ)) h)) :=
  SimpleClass.equivOfEquivalence (braidedCenterEquivalence h n).symm (inducedSimpleClass h n Q)

omit [Fintype (SimpleClass (Center (TwistedGradedVec (fun _ _ _ : G => (1 : ℂˣ)) h)))] in
private theorem fluxClass_character (Q : ProjectiveIrrep (centralizerMultiplier (fun _ _ _ : G => (1 : ℂˣ)) g)) (a b : G) :
    fluxCharacter (fluxClass h n Q).rep a b =
      (ConjugacySection.choose g).inducedCharacter Q.action a b := by
  let F := (braidedCenterEquivalence h n).inverse
  let s := ConjugacySection.choose g
  let e : (fluxClass h n Q).rep ≅ s.inducedCenter Q.action h :=
    SimpleClass.mapRepIso F (inducedSimpleClass h n Q) ≪≫
      F.mapIso (SimpleClass.repOfIso (simpleModule h n Q)) ≪≫ recoveryIso n (s.inducedCenter Q.action h)
  exact (fluxCharacter_iso e a b).trans (s.fluxCharacter_inducedCenter Q.action h a b)

private theorem rows_injective {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
    (hm : IsUnit M) {i j : ι} (hij : ∀ l, M i l = M j l) : i = j := by
  have eq : (Pi.single i 1 : ι → ℂ) = Pi.single j 1 := by
    apply Matrix.vecMul_injective_of_isUnit hm
    dsimp only
    rw [Matrix.single_one_vecMul, Matrix.single_one_vecMul]
    exact funext hij
  by_contra hne
  simpa [hne] using congrFun eq i

private theorem separate {A : Type*} [Category* A] [Abelian A] [Linear ℂ A]
    [MonoidalCategory A] [RigidCategory A] [MonoidalPreadditive A]
    [IsFusionCategory ℂ A] [BraidedCategory A] (r : RibbonStructure A) (hm : r.IsModular ℂ)
    {i j : SimpleClass A} (e : ∀ l, r.sMatrix ℂ i l = r.sMatrix ℂ j l) : i = j := by
  let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := A)
  let := Fintype.ofFinite (SimpleClass A)
  exact rows_injective ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hm)) e

set_option maxHeartbeats 1200000 in
/-- Duality of simple labels for the untwisted double. Inverting the flux
and taking the contragredient gives the conjugate S-row by reindexing the
commuting-pair formula. Modularity identifies the corresponding simple. -/
theorem dual_fluxClass (Q : ProjectiveIrrep (centralizerMultiplier (fun _ _ _ : G => (1 : ℂˣ)) g)) :
    fusionDualClass ℂ (fluxClass h n Q) = fluxClass h n (dualFiber Q) := by
  apply separate (centerRibbon h) (centerRibbon_modular h)
  intro l
  obtain ⟨j,rfl⟩ := (centerClassification h n).surjective l
  rw [sMatrix_dual_left, TwistedGradedVec.sMatrix_eq_sum, TwistedGradedVec.sMatrix_eq_sum,
    map_sum, ← Equiv.sum_comp (Equiv.inv G) (fun a =>
      conj (∑ b : G, fluxCharacter (fluxClass h n Q).rep a b *
        fluxCharacter (centerClassification h n j).rep b a))]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Equiv.inv_apply, map_mul, fluxClass_character, fluxCharacter_label,
    labelCharacter, dual_inducedCharacter Q (ConjugacySection.choose g),
    conjugate_value, starRingEnd_self_apply]

end CatLib.TwistedDouble
end
