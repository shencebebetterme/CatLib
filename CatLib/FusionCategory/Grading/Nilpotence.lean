/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:14:56 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CentralSeries
public import CatLib.CategoryTheory.Monoidal.Duality.Invertible

/-! # Nilpotence along towers of extensions

A grading with neutral part `P` on `Q` forces `Q_ad ≤ P`. Thus each
cyclic extension adds at most one step to the upper central series.
This yields the implications from solvable and group-theoretical to
weakly group-theoretical for the actual Morita partners in the definitions.

See Etingof, Nikshych and Ostrik, *Weakly group-theoretical and solvable
fusion categories*, §§1–2.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
open scoped Classical
namespace CatLib
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

section Closure
variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [RigidCategory C]

/-- The intersection defining `⟨P⟩` inherits all tensor subcategory operations. -/
theorem tensorSerreClosure_isTensor (P : ObjectProperty C) :
    IsTensorSubcategory (tensorSerreClosure P) where
  unit _ h _ _ := h.unit
  sum V hv Q h s j := h.sum V (fun i => hv i Q h s j)
  subquotient e hx Q h s j := h.subquotient e (hx Q h s j)
  tensor hx hy Q h s j := h.tensor (hx Q h s j) (hy Q h s j)
  dual hx := ⟨fun Q h s j => (h.dual (hx Q h s j)).1,
    fun Q h s j => (h.dual (hx Q h s j)).2⟩

theorem adjointSubcategory_mono : Monotone (adjointSubcategory (C := C)) := by
  intro P Q h X hx R hr s j
  apply hx R hr s
  rintro Y ⟨Z,hz,u,e⟩
  exact j Y ⟨Z,h _ hz,u,e⟩

/-- All sums of units lie in every level of the upper central series. -/
theorem units_le_upperCentral (n : ℕ) : IsSumOfTensorUnits (C := C) ≤ tensorUpperCentral n := by
  cases n with
  | zero => exact fun _ _ => trivial
  | succ n =>
    rintro X ⟨m,⟨e⟩⟩ Q h _ _
    exact h.of_iso e.symm (h.sum _ (fun _ => h.unit))

/-- Every stage of a cyclic tower is itself a tensor subcategory. -/
theorem CyclicallyNilpotentSubcategory.isTensor {P : ObjectProperty C}
    (h : CyclicallyNilpotentSubcategory P) : IsTensorSubcategory P := by
  cases h with
  | trivial => exact tensorSerreClosure_isTensor _
  | extension _ hq _ => exact hq

end Closure

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

/-- The tensor subcategory on the single label `[𝟙]`. -/
def ClosedSimpleClasses.trivial : ClosedSimpleClasses k C where
  mem i := i = fusionUnitClass k
  unit := rfl
  dual i hi := by
    subst i
    let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
    let := Fintype.ofFinite (SimpleClass C)
    let B := fusionBasedRingData (C := C) k
    have hu : B.basis (fusionUnitClass k) = 1 := fusionClassBasis_unit k
    change B.dual (fusionUnitClass k) = _
    apply B.basis.injective
    rw [← B.anti_basis, hu, map_one, MulOpposite.unop_one]
  mul i j l hi hj hn := by
    subst i j
    let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
    let := Fintype.ofFinite (SimpleClass C)
    let B := fusionBasedRingData (C := C) k
    have hu : B.basis (fusionUnitClass k) = 1 := fusionClassBasis_unit k
    apply Eq.symm
    apply (B.occurs_unit_right hu _ l).mp
    change (fusionClassBasis k).repr
      (fusionClassBasis k (fusionUnitClass k) * fusionClassBasis k (fusionUnitClass k)) l ≠ 0
    rw [fusionClassBasis_mul_coeff, Nat.cast_ne_zero]
    exact hn

include k in
/-- The tensor Serre closure of `𝟙` consists exactly of finite sums of units. -/
theorem tensorSerreClosure_unit :
    tensorSerreClosure (fun X : C => X = 𝟙_ C) = IsSumOfTensorUnits := by
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
  let := Fintype.ofFinite (SimpleClass C)
  let S := ClosedSimpleClasses.trivial (C := C) k
  funext X
  apply propext
  constructor
  · intro hx
    apply (simpleSupport_unit_iff k X).mp
    exact hx S.property S.isTensor (S.isTensor.serre k)
      (fun Y h => h.symm ▸ S.isTensor.unit)
  · rintro ⟨n,⟨e⟩⟩ Q h _ _
    exact h.of_iso e.symm (h.sum _ (fun _ => h.unit))

include k in
/-- In a pointed fusion category the first adjoint already equals `Vec`. -/
theorem pointed_adjoint_eq_units (p : IsPointedTensorCategory (C := C)) :
    adjointSubcategory ⊤ = IsSumOfTensorUnits (C := C) := by
  apply le_antisymm
  · rw [← tensorSerreClosure_unit k]
    intro X hx Q h s j
    apply hx Q h s
    rintro Y ⟨Z,_,hz,⟨e⟩⟩
    obtain ⟨_, _⟩ := (p Z hz).pairing_isIso (Zᘁ : C)
    exact h.of_iso (asIso (η_ Z (Zᘁ : C)) ≪≫ e.symm) h.unit
  · exact units_le_upperCentral 1

include k in
theorem nilpotent_of_pointed (p : IsPointedTensorCategory (C := C)) : IsNilpotentFusion C :=
  ⟨1, fun X => Iff.of_eq (congrFun (pointed_adjoint_eq_units k p) X)⟩

/-- A group-theoretical category has a pointed, hence nilpotent, Morita partner. -/
theorem weaklyGroupTheoretical_of_groupTheoretical (h : IsGroupTheoreticalFusion k C) :
    IsWeaklyGroupTheoreticalFusion k C := by
  obtain ⟨D,hd,e⟩ := h
  exact ⟨D, nilpotent_of_pointed k hd, e⟩

include k in
/-- If `Q` is a cyclic extension of `P`, then `Q_ad ≤ P`. Only the
multiplication and neutral-fibre properties of the grading are needed. -/
theorem IsCyclicFusionExtension.adjoint_le {P Q : ObjectProperty C} (h : IsCyclicFusionExtension P Q)
    (hp : IsTensorSubcategory P) (hq : IsTensorSubcategory Q) :
    adjointSubcategory Q ≤ P := by
  obtain ⟨le,n,_,d,_,neutral,mul⟩ := h
  let u : {i : SimpleClass C // Q i.rep} :=
    ⟨fusionUnitClass k, le _ (hp.of_iso (fusionUnitClassRepIso k).symm hp.unit)⟩
  have hu : d u = 0 := (neutral u).mp (hp.of_iso (fusionUnitClassRepIso k).symm hp.unit)
  intro X hx
  apply hx P hp (hp.serre k)
  rintro Y ⟨V,hv,hV,⟨e⟩⟩
  apply hp.of_iso e.symm
  let := simple_rightDual k V
  let i : {i : SimpleClass C // Q i.rep} :=
    ⟨SimpleClass.of V, hq.of_iso (SimpleClass.repOfIso V).symm hv⟩
  let j : {i : SimpleClass C // Q i.rep} :=
    ⟨SimpleClass.of (Vᘁ : C), hq.of_iso (SimpleClass.repOfIso (Vᘁ : C)).symm (hq.dual hv).2⟩
  let t : i.val.rep ⊗ j.val.rep ≅ V ⊗ Vᘁ := SimpleClass.repOfIso V ⊗ᵢ SimpleClass.repOfIso _
  have grade (l : {i : SimpleClass C // Q i.rep}) (f : l.val.rep ⟶ V ⊗ Vᘁ) (hf : f ≠ 0) :
      d l = d i + d j :=
    mul i j l ⟨f ≫ t.inv, fun he => hf ((cancel_mono t.inv).mp (by simpa using he))⟩
  have hu' : d u = d i + d j := by
    apply grade u ((fusionUnitClassRepIso k).hom ≫ η_ V (Vᘁ : C))
    intro hz
    exact (exactPairing_maps_ne_zero V (Vᘁ : C) (id_nonzero _)).1
      ((cancel_epi (fusionUnitClassRepIso k).hom).mp (by simpa using hz))
  apply (hp.iff_support k _).mpr
  rintro l ⟨f,hf⟩
  let := mono_of_nonzero_from_simple hf
  let l' : {i : SimpleClass C // Q i.rep} := ⟨l, hq.of_mono f (hq.tensor hv (hq.dual hv).2)⟩
  exact (neutral l').mpr ((grade l' f hf).trans (hu'.symm.trans hu))

include k in
/-- Iterated adjoints descend any finite tower of cyclic extensions,
even if the tower is a proper subcategory of the ambient category. -/
theorem CyclicallyNilpotentSubcategory.adjoint_tower {P : ObjectProperty C}
    (h : CyclicallyNilpotentSubcategory P) :
    ∃ n : ℕ, adjointSubcategory^[n] P ≤ IsSumOfTensorUnits := by
  induction h with
  | trivial =>
    exact ⟨0, (tensorSerreClosure_unit (C := C) k).le⟩
  | extension prev hq grading ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨n+1, ?_⟩
    rw [Function.iterate_succ_apply]
    exact ((adjointSubcategory_mono.iterate n) (grading.adjoint_le k prev.isTensor hq)).trans hn

include k in
theorem nilpotent_of_cyclicallyNilpotent
    (h : CyclicallyNilpotentSubcategory (⊤ : ObjectProperty C)) : IsNilpotentFusion C := by
  obtain ⟨n,hn⟩ := h.adjoint_tower k
  have e (m : ℕ) : adjointSubcategory^[m] (⊤ : ObjectProperty C) = tensorUpperCentral m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, tensorUpperCentral]
  rw [e] at hn
  exact ⟨n, fun X => ⟨hn X, units_le_upperCentral n X⟩⟩

/-- A solvable fusion category is weakly group-theoretical, with the same
Morita partner for both properties. -/
theorem weaklyGroupTheoretical_of_solvable (h : IsSolvableFusion k C) :
    IsWeaklyGroupTheoreticalFusion k C := by
  obtain ⟨D,hd,e⟩ := h
  exact ⟨D, nilpotent_of_cyclicallyNilpotent k hd, e⟩

end CatLib
