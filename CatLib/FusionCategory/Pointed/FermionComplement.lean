/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 20:29:10 +08:00
-/
module

public import CatLib.FusionCategory.Witt.Fermion
public import CatLib.FusionCategory.Pointed.InvertibleSubcategory
public import CatLib.FusionCategory.Pointed.BraidedQuadratic
public import CatLib.GroupTheory.PreMetricComplement
public import CatLib.FusionCategory.Dimension.Join

/-! # A complement to a fermion in the pointed part

A fermion centralizing the invertibles defines a nonsquare in the group
of invertible classes. A character detecting this nonsquare splits the
pointed part, even when the ambient category is not pointed.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
open scoped Classical
namespace CatLib
open PointedBraiding
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C] [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
local notation "G" => (Skeleton C)ˣ
local notation "T" => Multiplicative (ZMod 2)
local notation "P" => ClosedSimpleClasses.invertibles k C

namespace IsFermion

variable {f : SimpleClass C} (hf : IsFermion f.rep)

/-- A character of the group of all invertibles sends the given central
fermion to the nonidentity in `ℤ/2`. -/
theorem exists_sign (tr : (P).centralizer.mem f) :
    ∃ χ : G →* T, χ ((isTensorInvertible_iff_isUnit f.rep).mp hf.invertible).unit =
      Multiplicative.ofAdd 1 := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let label (v : G) := @SimpleClass.of C _ _ (rep v) (PointedBraiding.invertible v).simple
  let : Finite G := Finite.of_injective label (by
    intro a b eq
    apply Units.ext
    let := (PointedBraiding.invertible a).simple
    let := (PointedBraiding.invertible b).simple
    have e := toSkeleton_eq_toSkeleton_iff.mpr (SimpleClass.of_eq_iff.mp eq)
    simpa only [rep, toSkeleton_fromSkeleton_obj] using e)
  let s := hasScalarEnd_unit k (C := C)
  let Q := preMetricForm s
  let u := ((isTensorInvertible_iff_isUnit f.rep).mp hf.invertible).unit
  let e : f.rep ≅ rep u :=
    (toSkeleton_eq_toSkeleton_iff.mp (toSkeleton_fromSkeleton_obj u.val).symm).some
  have non : Q.q u ≠ 1 := by
    intro one
    have id := self_spec_of_iso s e
    change self s u = 1 at one
    rw [one, Units.val_one, one_smul] at id
    let : Simple (f.rep ⊗ f.rep) := (hf.invertible.tensor hf.invertible).simple
    have contrary : (-1 : k) = 1 := smul_left_injective k (id_nonzero (f.rep ⊗ f.rep))
      (by simpa using hf.crossing.symm.trans id)
    norm_num at contrary
  have rad (v : G) : polarization Q.q u v = 1 := by
    change polarization (self s) u v = 1
    rw [polarization, self_mul, mul_div_cancel_left, monodromy_comm s v u]
    have hv : (P).property (rep v) := by
      rw [ClosedSimpleClasses.invertibles_property]
      exact fun Q _ _ inc => inc _ (PointedBraiding.invertible v)
    have tv : Centralizes (rep u) (rep v) := ((tr _ hv).symm.of_mono_right e.inv).symm
    have mon := monodromy_spec s u v
    change (doubleBraiding (rep u) (rep v)).hom = _ at mon
    rw [tv] at mon
    let : Simple (rep u ⊗ rep v) := ((PointedBraiding.invertible u).tensor (PointedBraiding.invertible v)).simple
    exact Units.ext (smul_left_injective k (id_nonzero _) (by simpa using mon.symm))
  exact Q.exists_sign_character u non rad

/-- Invertibles in the kernel of a sign character form a fusion subcategory. -/
def evenInvertibles (χ : G →* T) : ClosedSimpleClasses k C := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  refine ClosedSimpleClasses.ofTensorClosed k
    (fun i => ∃ u : G, u.val = toSkeleton i.rep ∧ χ u = 1)
    ⟨1, (toSkeleton_eq_toSkeleton_iff.mpr ⟨fusionUnitClassRepIso k⟩).symm, map_one χ⟩ ?_
  rintro i j l ⟨u, hu, eu⟩ ⟨v, hv, ev⟩ occ
  have hi := (isTensorInvertible_iff_isUnit i.rep).mpr ⟨u, hu⟩
  have hj := (isTensorInvertible_iff_isUnit j.rep).mpr ⟨v, hv⟩
  let := (hi.tensor hj).simple
  obtain ⟨a, ha⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero occ)
  let := isIso_of_hom_simple ha
  refine ⟨u * v, ?_, by rw [map_mul, eu, ev, one_mul]⟩
  rw [Units.val_mul, hu, hv, ← Skeleton.toSkeleton_tensorObj]
  exact toSkeleton_eq_toSkeleton_iff.mpr ⟨(asIso a).symm⟩

include hf in
/-- The even part excludes `f` and generates all invertibles together with
any pointed subcategory containing `f`. -/
theorem exists_pointed_complement (tr : (P).centralizer.mem f) :
    ∃ S : ClosedSimpleClasses k C, S ≤ (P) ∧ ¬ S.mem f ∧
      ∀ A : ClosedSimpleClasses k C, A ≤ (P) → A.mem f → S ⊔ A = (P) := by
  obtain ⟨χ, odd⟩ := hf.exists_sign tr
  let u := ((isTensorInvertible_iff_isUnit f.rep).mp hf.invertible).unit
  let S := evenInvertibles (k := k) χ
  have le : S ≤ (P) := by
    rintro i ⟨v, hv, _⟩
    exact (isTensorInvertible_iff_isUnit i.rep).mpr ⟨v, hv⟩
  refine ⟨S, le, ?_, ?_⟩
  · rintro ⟨v, hv, ev⟩
    have eq : v = u := Units.ext hv
    rw [eq] at ev
    exact (by decide : (1 : T) ≠ Multiplicative.ofAdd 1) (ev.symm.trans odd)
  intro A ha fa
  apply le_antisymm (sup_le le ha)
  intro i hi
  let v := ((isTensorInvertible_iff_isUnit i.rep).mp hi).unit
  have cases : ∀ a : T, a = 1 ∨ a = Multiplicative.ofAdd 1 := by decide
  rcases cases (χ v) with even | eq
  · exact le_sup_left (a := S) (b := A) (show S.mem i from ⟨v, rfl, even⟩)
  let w := v * u⁻¹
  let := FusionCategory.simpleUnit (C := C) k
  let := (PointedBraiding.invertible w).simple
  let j := SimpleClass.of (rep w)
  have val : toSkeleton j.rep = w.val :=
    (toSkeleton_eq_toSkeleton_iff.mpr ⟨SimpleClass.repOfIso (rep w)⟩).trans
      (toSkeleton_fromSkeleton_obj _)
  have hj : S.mem j := ⟨w, val.symm, by
    change χ u = _ at odd
    rw [show w = v * u⁻¹ from rfl, map_mul, map_inv, eq, odd, mul_inv_cancel]⟩
  have e : Nonempty (i.rep ≅ j.rep ⊗ f.rep) := by
    apply toSkeleton_eq_toSkeleton_iff.mp
    rw [Skeleton.toSkeleton_tensorObj, val]
    change v.val = w.val * u.val
    rw [← Units.val_mul, show w * u = v by simp [w]]
  obtain ⟨e⟩ := e
  apply ((S ⊔ A).simple_rep i).mp
  have hj' : (S ⊔ A).mem j := (show S ≤ S ⊔ A from le_sup_left) hj
  have hf' : (S ⊔ A).mem f := (show A ≤ S ⊔ A from le_sup_right) fa
  exact (S ⊔ A).isTensor.of_iso e.symm ((S ⊔ A).isTensor.tensor
    (((S ⊔ A).simple_rep _).mpr hj') (((S ⊔ A).simple_rep _).mpr hf'))

end IsFermion
end CatLib
