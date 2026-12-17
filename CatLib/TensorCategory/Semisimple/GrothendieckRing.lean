/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:05:10 +08:00
-/
module

public import CatLib.TensorCategory.SimpleDualPermutation
public import CatLib.TensorCategory.Semisimple.SemisimpleDuality
public import CatLib.TensorCategory.Exactness.ProjectiveTensorPairing
public import CatLib.FusionRing.PositiveBasisModules

/-! # The based ring of a semisimple multitensor category (EGNO 4.9.1)

Use the actual Grothendieck ring and the free simple basis, with no finite-rank
assumption. The unit-support functional on `[X]` is `dim Hom(X, 𝟙)`, so the
pairing of two simples reduces by rigidity to Schur's lemma.
-/

@[expose] public section
noncomputable section
namespace CatLib.GrothendieckRing

open CategoryTheory Limits MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance 2000] RightRigidCategory.rightDual

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
    (ss : ∀ X : C, IsFiniteSemisimple X)

section
variable [IsMultitensorCategory k C]

local notation "B" => compositionPositiveBasis (C := C) k
local notation "R" => GrothendieckRing C

include ss in
/-- An object's coordinate at the simple `i` is `dim Hom(i.rep, X)`. -/
theorem coordinates_hom (X : C) (i : SimpleClass C) :
    coordinates k (of X) i = (Module.finrank k (i.rep ⟶ X) : ℤ) := by
  have := projective_of_semisimple ss i.rep
  obtain ⟨s⟩ := LocallyFinite.finite_length (k := k) X
  induction s with
  | zero hz =>
    have := (hz.unique_from i.rep).some
    rw [coordinates_of, objectGrothendieckClass_zero k hz, Module.finrank_zero_of_subsingleton]
    simp
  | snoc S h simple prev ih =>
    rw [of_shortExact S h, map_add, Finsupp.add_apply, ih,
      finrank_projectiveHom_shortExact k _ S h, Nat.cast_add, coordinates_of k S.X₃,
      objectGrothendieckClass_simple k S.X₃, finrank_hom_simple_simple k i.rep S.X₃]
    simp [Finsupp.single_apply, ← SimpleClass.of_eq_iff, eq_comm]

include ss in
/-- The unit-support functional on a simple class counts maps to the unit. -/
theorem tau_simple (i : SimpleClass C) :
    (B).tau (of i.rep) = (Module.finrank k (i.rep ⟶ 𝟙_ C) : ℤ) := by
  have h : (B).basis i = of i.rep := compositionBasis_apply k _
  have e : (B).basis.repr 1 i = (Module.finrank k (i.rep ⟶ 𝟙_ C) : ℤ) := by
    rw [← of_unit]
    exact coordinates_hom k ss _ _
  rw [← h, ← e, PositiveBasis.tau_basis]
  split
  · exact (by assumption : (B).basis.repr 1 i = 0).symm
  · exact ((B).unit_coeff_eq_one i (by assumption)).symm

include ss in
/-- The unit-support functional on any class `[X]` is `dim Hom(X, 𝟙)`. -/
theorem tau_of (X : C) :
    (B).tau (of X) = (Module.finrank k (X ⟶ 𝟙_ C) : ℤ) := by
  obtain ⟨s⟩ := LocallyFinite.finite_length (k := k) X
  induction s with
  | @zero Z hz =>
    have := (hz.unique_to (𝟙_ C)).some
    have e : of Z = 0 := by
      rw [← ofCoordinates_class k Z, objectGrothendieckClass_zero k hz, map_zero]
    rw [e, map_zero, Module.finrank_zero_of_subsingleton, Nat.cast_zero]
  | snoc S h simple prev ih =>
    have := projective_of_semisimple ss S.X₃
    let I := 𝟙_ C
    let b : (S.X₁ ⊞ S.X₃ ⟶ I) ≃ₗ[k] (S.X₁ ⟶ I) × (S.X₃ ⟶ I) :=
      { toFun f := (biprod.inl ≫ f, biprod.inr ≫ f)
        invFun x := biprod.desc x.1 x.2
        left_inv f := by apply biprod.hom_ext' <;> simp
        right_inv x := by simp
        map_add' f g := by simp
        map_smul' r f := by simp }
    have dim := ((Linear.homCongr k h.splittingOfProjective.isoBinaryBiproduct
      (Iso.refl I)).trans b).finrank_eq.trans (Module.finrank_prod ..)
    let e := SimpleClass.repOfIso S.X₃
    rw [of_shortExact S h, map_add, ih, dim, Nat.cast_add, ← of_iso e,
      tau_simple k ss, (Linear.homCongr k e (Iso.refl I)).finrank_eq]

include ss in
/-- After passing to classes, the double dual is the identity in the
semisimple case. No monoidal identification with the double dual is needed. -/
theorem dualHom_involutive : Function.Involutive (fun x : R => (dualHom k x).unop) := by
  intro r
  obtain ⟨x, rfl⟩ := RingQuot.mkRingHom_surjective _ r
  induction x using FreeRing.induction_on with
  | neg_one => simp
  | of X =>
    change (dualHom k (dualHom k (of X)).unop).unop = of X
    simp only [dualHom_of, MulOpposite.unop_op]
    exact of_iso (semisimple_iso_doubleDual k ss X).some.symm
  | add x y hx hy => simp only [map_add, MulOpposite.unop_add, hx, hy]
  | mul x y hx hy => simp only [map_mul, MulOpposite.unop_mul, hx, hy]

/-- The ring anti-isomorphism induced by rigid duality. -/
def dualEquiv : R ≃+* Rᵐᵒᵖ where
  __ := dualHom k
  invFun x := (dualHom k x.unop).unop
  left_inv := dualHom_involutive k ss
  right_inv x := MulOpposite.unop_injective (dualHom_involutive k ss x.unop)

/-- The simple class of the right dual of a representative. -/
def dualClass (i : SimpleClass C) : SimpleClass C :=
  @SimpleClass.of _ _ _ (i.repᘁ) (simple_duals_of_semisimple k i.rep (ss _) (ss _)).2

theorem dualClass_involutive : Function.Involutive (dualClass k ss) := by
  intro i
  have e : (dualClass k ss i).rep ≅ (i.repᘁ : C) :=
    @SimpleClass.repOfIso _ _ _ _ (simple_duals_of_semisimple k i.rep (ss _) (ss _)).2
  have := (simple_duals_of_semisimple k (dualClass k ss i).rep (ss _) (ss _)).2
  apply Eq.trans _ i.of_rep
  exact SimpleClass.of_eq_iff.mpr ⟨(dualIso e).symm ≪≫
    (semisimple_iso_doubleDual k ss i.rep).some.symm⟩

/-- The pairing of simple basis vectors detects duality of simples. -/
theorem tau_mul_simple (i j : SimpleClass C) :
    (B).tau (of i.rep * of j.rep) = if i = dualClass k ss j then 1 else 0 := by
  have := (simple_duals_of_semisimple k j.rep (ss _) (ss _)).2
  let e := (tensorRightHomLinearEquiv k i.rep j.rep (j.repᘁ) (𝟙_ C)).trans
    (Linear.homCongr k (Iso.refl i.rep) (λ_ (j.repᘁ)))
  rw [← of_tensor, tau_of k ss, e.finrank_eq, finrank_hom_simple_simple k]
  simp [← SimpleClass.of_eq_iff, dualClass]

/-- EGNO 4.9.1. The Grothendieck ring of a semisimple multitensor category
is a based ring, even when there are infinitely many simple classes. -/
def semisimpleBasedRingData : BasedRingData (SimpleClass C) R where
  toPositiveBasis := B
  dual := (dualClass_involutive k ss).toPerm _
  dual_involutive := dualClass_involutive k ss
  anti := dualEquiv k ss
  anti_basis i := by
    change (dualHom k (compositionBasis k i)).unop = compositionBasis k (dualClass k ss i)
    rw [compositionBasis_apply, compositionBasis_apply, dualHom_of, MulOpposite.unop_op]
    exact (of_iso (@SimpleClass.repOfIso _ _ _ _
      (simple_duals_of_semisimple k i.rep (ss _) (ss _)).2)).symm
  tau_mul i j := by
    change (B).tau (compositionBasis k i * compositionBasis k j) =
      if i = dualClass k ss j then 1 else 0
    rw [compositionBasis_apply, compositionBasis_apply, tau_mul_simple]

/-- Finite simple rank gives a multifusion ring with the same basis. -/
theorem semisimpleBasedRingData_isMultifusion [Finite (SimpleClass C)] :
    (semisimpleBasedRingData k ss).IsMultifusion :=
  inferInstanceAs (Finite (SimpleClass C))

end

/-- For a tensor category the tensor unit is simple, so this based ring is unital. -/
theorem semisimpleBasedRingData_isUnital [IsTensorCategory k C] :
    (semisimpleBasedRingData k ss).IsUnital :=
  compositionPositiveBasis_isUnital k

/-- A simple tensor unit and finite simple rank give a fusion ring. -/
theorem semisimpleBasedRingData_isFusion [IsTensorCategory k C] [Finite (SimpleClass C)] :
    (semisimpleBasedRingData k ss).IsFusion :=
  ⟨semisimpleBasedRingData_isMultifusion k ss, semisimpleBasedRingData_isUnital k ss⟩

end CatLib.GrothendieckRing
