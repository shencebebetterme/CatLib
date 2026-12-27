/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:04:37 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.Affine.Character.Theorems.Image
public import CatLib.HopfAlgebra.Quantum.Affine.Character.Theorems.Injective

/-! # Virtual q-characters as a subring

The Leibniz rule makes the joint kernel of the screening operators a subring of
the Laurent polynomial ring. This gives unique virtual products on the additive
Grothendieck group independently of the choice of a tensor action on modules.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.QuantumAffine

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

/-- An additive map on the Grothendieck group is determined by its values on module classes. -/
@[ext]
theorem RepGroup.hom_ext {A : Type*} [AddCommGroup A] {φ ψ : RepGroup C q →+ A}
    (h : ∀ V : TypeOneModule C q, φ (RepGroup.of C q V) = ψ (RepGroup.of C q V)) : φ = ψ := by
  ext x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  let π := QuotientAddGroup.mk' (repRelations C q)
  have he : φ.comp π = ψ.comp π := FreeAbelianGroup.lift.symm.injective (funext h)
  exact DFunLike.congr_fun he y

variable [Fintype I] [DecidableEq I]

/-- The joint kernel of all screening operators, closed under multiplication by Leibniz. -/
def screeningSubring (C : CartanDatum I) (q : ℂˣ) : Subring (QCharacterRing I) where
  carrier := {P | ∀ i, screeningOperator C q i P = 0}
  zero_mem' i := map_zero _
  add_mem' {P Q} hp hq i := by rw [map_add, hp i, hq i, add_zero]
  neg_mem' {P} hp i := by rw [map_neg, hp i, neg_zero]
  one_mem' i := by
    have h := screeningOperator_mul (C := C) (q := q) (i := i) 1 1
    simpa using h.symm
  mul_mem' {P Q} hp hq i := by rw [screeningOperator_mul, hp i, hq i, smul_zero, smul_zero, add_zero]

variable (hfin : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)

include hfin hq in
/-- The q-character identifies the additive Grothendieck group with the screening subring. -/
theorem exists_qCharacterEquiv :
    ∃ e : RepGroup C q ≃+ screeningSubring C q,
      ∀ V : TypeOneModule C q, ↑(e (RepGroup.of C q V)) = qCharacter C q V := by
  obtain ⟨φ, hφ, hinj⟩ := exists_injective_addMonoidHom_qCharacter C q hfin hq
  obtain ⟨ψ, hψ, hr⟩ := qCharacter_range_eq_ker_screeningOperator C q hfin hq
  have he : ψ = φ := RepGroup.hom_ext (fun V => (hψ V).trans (hφ V).symm)
  subst ψ
  let f : RepGroup C q →+ screeningSubring C q :=
    φ.codRestrict (screeningSubring C q).toAddSubgroup (fun x => (hr _).mp ⟨x, rfl⟩)
  have hbij : Function.Bijective f := by
    refine ⟨fun _ _ h => hinj (congrArg Subtype.val h), fun P => ?_⟩
    obtain ⟨x, hx⟩ := (hr _).mpr P.property
    exact ⟨x, Subtype.ext hx⟩
  exact ⟨AddEquiv.ofBijective f hbij, hφ⟩

/-- The additive identification with the joint kernel. -/
def qCharacterEquiv : RepGroup C q ≃+ screeningSubring C q :=
  (exists_qCharacterEquiv hfin hq).choose

@[simp]
theorem qCharacterEquiv_of (V : TypeOneModule C q) :
    ↑(qCharacterEquiv hfin hq (RepGroup.of C q V)) = qCharacter C q V :=
  (exists_qCharacterEquiv hfin hq).choose_spec V

/-- Each product of virtual q-characters comes from a unique virtual class. -/
theorem existsUnique_qCharacter_mul (x y : RepGroup C q) :
    ∃! z, qCharacterEquiv hfin hq z =
      qCharacterEquiv hfin hq x * qCharacterEquiv hfin hq y :=
  (qCharacterEquiv hfin hq).bijective.existsUnique _

end CatLib.QuantumGroup.QuantumAffine
