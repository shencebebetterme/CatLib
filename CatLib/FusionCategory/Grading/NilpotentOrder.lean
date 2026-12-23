/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 00:03:27 +08:00
-/
module

public import CatLib.FusionCategory.Grading.NilpotentMass
public import CatLib.FusionCategory.Grading.TensorOrder
public import Mathlib.GroupTheory.PGroup

/-! # Return times of simple objects and prime divisors of nilpotent fusion categories

Descend through the universal grading of each neutral subcategory, retaining
the original simple labels throughout. A return of the tensor unit constrains
the degree at every stage that still contains the given simple.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [FusionCategory k C]
  [Fintype (SimpleClass C)]

namespace ClosedSimpleClasses
attribute [local instance] fusionCategory
local notation "Sub" => ClosedSimpleClasses k C

theorem degree_dvd_return (S : Sub) [Fintype (SimpleClass S.Category)]
    {G : Type*} [Group G] (d : FusionGrading k S.Category G) {i : SimpleClass C}
    (hi : S.mem i) {n : ℕ} {f : 𝟙_ C ⟶ tensorPowerObject i.rep n} (hf : f ≠ 0) :
    orderOf (d.degree (S.simpleEquiv.symm ⟨i,hi⟩)) ∣ n := by
  let X : S.Category := ⟨i.rep,(S.simple_rep i).mpr hi⟩
  let : S.property.ι.PreservesMonomorphisms :=
    S.property.preservesMonomorphisms_ι_of_isNormalEpiCategory
  let : Simple X := @Functor.simple_of_simple_obj _ _ _ _ _ _ S.property.ι _ _ _ _ X
    (inferInstanceAs (Simple i.rep))
  have lab : S.simpleEquiv (SimpleClass.of X) = ⟨i,hi⟩ := by
    apply Subtype.ext
    rw [S.simpleEquiv_val]
    let : Simple (S.property.ι.obj (SimpleClass.of X).rep) := S.simple_underlying _
    let : Simple (S.property.ι.obj X) := S.simple_underlying X
    exact (SimpleClass.of_eq_iff.mpr ⟨S.property.ι.mapIso (SimpleClass.repOfIso X)⟩).trans
      (SimpleClass.of_rep i)
  have pow (m : ℕ) : (tensorPowerObject X m).obj = tensorPowerObject i.rep m := by
    induction m with
    | zero => rfl
    | succ j ih =>
      change i.rep ⊗ (tensorPowerObject X j).obj = i.rep ⊗ tensorPowerObject i.rep j
      rw [ih]
  let g : 𝟙_ S.Category ⟶ tensorPowerObject X n := S.property.homMk (f ≫ eqToHom (pow n).symm)
  rw [← lab,Equiv.symm_apply_apply]
  apply d.orderOf_dvd_of_unit_map (X := X) (f := g)
  · exact (d.component k _ _).prop_of_iso (SimpleClass.repOfIso X)
      ((d.component_simple_rep _ _).mpr rfl)
  · intro zero
    apply hf
    apply (cancel_mono (eqToHom (pow n).symm)).mp
    rw [zero_comp]
    exact congrArg (fun t => S.property.ι.map t) zero

theorem nilpotent_induction (nil : IsNilpotentFusion C) (P : Sub → Prop)
    (base : P (trivial k))
    (step : ∀ (S : Sub) [Fintype (SimpleClass S.Category)]
      [Nontrivial (fusionUniversalGradingGroup k S.Category)],
      S.natOrder = Nat.card (fusionUniversalGradingGroup k S.Category) *
        (S.neutralLabels (fusionUniversalGrading k S.Category)).natOrder →
      P (S.neutralLabels (fusionUniversalGrading k S.Category)) → P S) (S : Sub) : P S := by
  let : Finite (ClosedSimpleClasses k C) :=
    Finite.of_injective (fun A => (A : Set (SimpleClass C))) SetLike.coe_injective
  induction S using WellFoundedLT.induction with
  | ind S ih =>
    let := SimpleClass.fintype k S.Category
    let U := fusionUniversalGradingGroup k S.Category
    cases subsingleton_or_nontrivial U
    case inl =>
      have eq : S = trivial k := by
        apply le_antisymm _ S.trivial_le
        apply (S.property_le_iff _).mp
        rw [S.property_eq_units_of_trivial_grading nil]
        exact fun X hx => (trivial_property X).mpr hx
      exact eq.symm ▸ base
    case inr =>
      let : Finite U := fusionUniversalGradingGroup_finite k S.Category
      let := Fintype.ofFinite U
      let d := fusionUniversalGrading k S.Category
      have eq := S.neutral_fpDim d (fusionUniversalGrading_faithful k S.Category)
      apply step S
      · rw [Nat.card_eq_fintype_card]
        apply Nat.cast_injective (R := ℝ)
        rw [Nat.cast_mul,natOrder_cast nil,natOrder_cast nil]
        exact eq
      apply ih
      refine lt_of_le_of_ne (fun _ ⟨hi, _⟩ => hi) ?_
      intro e
      rw [e] at eq
      have card : (1 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.one_lt_card
      exact (lt_mul_of_one_lt_left S.fpDim_pos card).ne eq

/-- A return time coprime to the order of the subcategory forces the unit. -/
theorem unit_of_coprime_return (nil : IsNilpotentFusion C) (S : Sub) {i : SimpleClass C}
    (hi : S.mem i) {n : ℕ} {f : 𝟙_ C ⟶ tensorPowerObject i.rep n} (hf : f ≠ 0)
    (cop : n.Coprime S.natOrder) : i = fusionUnitClass k := by
  revert hi cop
  apply nilpotent_induction nil (fun T : Sub => T.mem i → n.Coprime T.natOrder →
    i = fusionUnitClass k) (fun h _ => h) _ S
  intro T _ _ eq ih hi cop
  let : Finite (fusionUniversalGradingGroup k T.Category) :=
    fusionUniversalGradingGroup_finite k T.Category
  let d := fusionUniversalGrading k T.Category
  rw [eq,Nat.coprime_mul_iff_right] at cop
  apply ih _ cop.2
  refine ⟨hi,orderOf_eq_one_iff.mp ?_⟩
  exact (cop.1.of_dvd_left (T.degree_dvd_return d hi hf)).eq_one_of_dvd
    (orderOf_dvd_natCard _)

/-- Prime-power return times suffice, including nonminimal ones. -/
theorem primePower_of_returns (nil : IsNilpotentFusion C) {p : ℕ} (hp : p.Prime)
    (h : ∀ i : SimpleClass C, ∃ a : ℕ, ∃ f : 𝟙_ C ⟶ tensorPowerObject i.rep (p ^ a), f ≠ 0)
    (S : Sub) : ∃ a : ℕ, S.natOrder = p ^ a := by
  let : Fact p.Prime := ⟨hp⟩
  apply nilpotent_induction nil (fun T : Sub => ∃ a : ℕ, T.natOrder = p ^ a)
    ⟨0,by rw [natOrder_trivial,pow_zero]⟩ _ S
  rintro T _ _ eq ⟨a,ha⟩
  let U := fusionUniversalGradingGroup k T.Category
  let : Finite U := fusionUniversalGradingGroup_finite k T.Category
  let d := fusionUniversalGrading k T.Category
  have group : IsPGroup p U := by
    intro g
    obtain ⟨j,rfl⟩ := fusionUniversalGrading_faithful k T.Category g
    obtain ⟨b,f,hf⟩ := h (T.simpleEquiv j).val
    refine ⟨b,orderOf_dvd_iff_pow_eq_one.mp ?_⟩
    have dv := T.degree_dvd_return d (T.simpleEquiv j).property hf
    simpa only [Subtype.coe_eta,Equiv.symm_apply_apply] using dv
  obtain ⟨b,hb⟩ := group.exists_card_eq
  exact ⟨b+a,by rw [eq,ha,hb,pow_add]⟩

end ClosedSimpleClasses

variable (k)

omit [Fintype (SimpleClass C)] in
theorem simpleTensorOrder_eq_one_iff (X : C) [Simple X] :
    simpleTensorOrder k X = 1 ↔ Nonempty (X ≅ 𝟙_ C) := by
  have m := simpleTensorOrder_spec k X
  constructor
  · intro e
    rw [e] at m
    obtain ⟨g,hg⟩ := m.1.2
    let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
    let : Simple (tensorPowerObject X 1) := Simple.of_iso (ρ_ X)
    let := isIso_of_hom_simple hg
    exact ⟨(asIso g ≪≫ (ρ_ X)).symm⟩
  · rintro ⟨e⟩
    apply le_antisymm _ m.1.1
    let := FusionCategory.simpleUnit (C := C) k
    exact m.2 ⟨Nat.one_pos,(e.symm ≪≫ (ρ_ X).symm).hom,
      by simpa only [Category.id_comp,zero_comp] using
        (cancel_mono (e.symm ≪≫ (ρ_ X).symm).hom).mp.mt (id_nonzero (𝟙_ C))⟩

omit [Fintype (SimpleClass C)] in
theorem simpleTensorOrder_two_of_selfDual (X : C) [Simple X] (ne : ¬ Nonempty (X ≅ 𝟙_ C))
    (e : Xᘁ ≅ X) : simpleTensorOrder k X = 2 := by
  have m := simpleTensorOrder_spec k X
  have pos := m.1.1
  have one := mt (simpleTensorOrder_eq_one_iff k X).mp ne
  let u := Iso.refl X ⊗ᵢ (e ≪≫ (ρ_ X).symm)
  have le : simpleTensorOrder k X ≤ 2 := m.2 ⟨by decide,η_ X (Xᘁ) ≫ u.hom,by
    exact fun h => (exactPairing_maps_ne_zero X (Xᘁ) (id_nonzero X)).1
      ((cancel_mono u.hom).mp (by rw [zero_comp,h]))⟩
  omega

/-- Natale 4.3, also for simple objects of positive prime-power order. -/
theorem IsNilpotentFusion.prime_dvd_of_tensorOrder (nil : IsNilpotentFusion C)
    (X : C) [Simple X] {p a : ℕ} (hp : p.Prime) (ha : 0 < a)
    (ord : simpleTensorOrder k X = p ^ a) :
    ∃ n : ℕ, fusionGlobalFPDim (C := C) k = n ∧ p ∣ n := by
  let S : ClosedSimpleClasses k C := ⊤
  refine ⟨S.natOrder,(ClosedSimpleClasses.natOrder_cast nil S).trans
    ClosedSimpleClasses.fpDim_top |>.symm,?_⟩
  by_contra nd
  have cop := (hp.coprime_iff_not_dvd.mpr nd).pow_left a
  have spec := (simpleTensorOrder_spec k X).1
  rw [ord] at spec
  obtain ⟨f,hf⟩ := spec.2
  let i := SimpleClass.of X
  have e (m : ℕ) : Nonempty (tensorPowerObject X m ≅ tensorPowerObject i.rep m) := by
    induction m with
    | zero => exact ⟨Iso.refl _⟩
    | succ m ih => exact ⟨(SimpleClass.repOfIso X).symm ⊗ᵢ ih.some⟩
  have eq := S.unit_of_coprime_return nil (i := i) trivial (f := f ≫ (e _).some.hom)
    (fun h => hf ((cancel_mono (e _).some.hom).mp (by rw [zero_comp,h]))) cop
  have one := (simpleTensorOrder_eq_one_iff k X).mpr
    ⟨(SimpleClass.repOfIso X).symm ≪≫ eqToIso (congrArg SimpleClass.rep eq) ≪≫
      fusionUnitClassRepIso k⟩
  exact (one_lt_pow₀ hp.one_lt ha.ne').ne (one.symm.trans ord)

/-- The self-dual simple in the parity conclusion must differ from the unit. -/
theorem IsNilpotentFusion.even_of_selfDual (nil : IsNilpotentFusion C)
    (X : C) [Simple X] (ne : ¬ Nonempty (X ≅ 𝟙_ C)) (e : Xᘁ ≅ X) :
    ∃ n : ℕ, fusionGlobalFPDim (C := C) k = n ∧ Even n := by
  obtain ⟨n,eq,dv⟩ := nil.prime_dvd_of_tensorOrder k X Nat.prime_two Nat.one_pos
    ((simpleTensorOrder_two_of_selfDual k X ne e).trans (pow_one _).symm)
  exact ⟨n,eq,even_iff_two_dvd.mpr dv⟩

/-- Natale 4.4(ii). Exponent zero occurs precisely for the trivial category. -/
theorem IsNilpotentFusion.primePower_of_tensorOrders (nil : IsNilpotentFusion C)
    {p : ℕ} (hp : p.Prime) (h : ∀ i : SimpleClass C, ∃ a : ℕ, simpleTensorOrder k i.rep = p ^ a) :
    ∃ m : ℕ, fusionGlobalFPDim (C := C) k = (p : ℝ) ^ m ∧
      (m = 0 ↔ (⊤ : ClosedSimpleClasses k C) = ClosedSimpleClasses.trivial k) := by
  let S : ClosedSimpleClasses k C := ⊤
  obtain ⟨m,hm⟩ := S.primePower_of_returns nil hp fun i => by
    obtain ⟨a,ha⟩ := h i
    exact ⟨a,ha ▸ (simpleTensorOrder_spec k i.rep).1.2⟩
  refine ⟨m,?_,?_⟩
  · rw [← ClosedSimpleClasses.fpDim_top,← ClosedSimpleClasses.natOrder_cast nil,hm,
      Nat.cast_pow]
  rw [← ClosedSimpleClasses.natOrder_one nil,hm]
  exact ⟨fun e => by rw [e,pow_zero],fun e => by
    by_contra pos
    exact (one_lt_pow₀ hp.one_lt pos).ne' e⟩

/-- Natale 4.5. In any grading, a rank-one component of degree of order
two has a self-dual simple of order two. Nilpotence is unnecessary. -/
theorem FusionGrading.tensorOrder_two_of_rank_one {G : Type*} [Group G]
    (d : FusionGrading k C G) (X : C) [Simple X]
    (ord : orderOf (d.degree (SimpleClass.of X)) = 2)
    (unique : ∀ i, d.degree i = d.degree (SimpleClass.of X) → i = SimpleClass.of X) :
    Nonempty (Xᘁ ≅ X) ∧ simpleTensorOrder k X = 2 := by
  let := simple_rightDual k X
  let g := d.degree (SimpleClass.of X)
  let h := d.degree (SimpleClass.of (Xᘁ))
  have hx : d.component k C g X := (d.component k C g).prop_of_iso (SimpleClass.repOfIso X)
    ((d.component_simple_rep _ _).mpr rfl)
  have hy : d.component k C h (Xᘁ) := (d.component k C h).prop_of_iso (SimpleClass.repOfIso _)
    ((d.component_simple_rep _ _).mpr rfl)
  let u := fusionUnitClassRepIso (C := C) k
  have prod : g * h = 1 :=
    (d.tensor_support hx hy (fusionUnitClass k) ⟨u.hom ≫ η_ X (Xᘁ),fun e =>
      (exactPairing_maps_ne_zero X (Xᘁ) (id_nonzero X)).1
        ((cancel_epi u.hom).mp (by simpa using e))⟩).symm.trans d.degree_unit
  have sqg : g * g = 1 := by rw [← sq,← ord]; exact pow_orderOf_eq_one _
  have sd := SimpleClass.of_eq_iff.mp (unique (SimpleClass.of (Xᘁ))
    (mul_left_cancel (prod.trans sqg.symm)))
  refine ⟨sd,simpleTensorOrder_two_of_selfDual k X ?_ sd.some⟩
  intro e
  have dv := d.degree_order_dvd X
  rw [ord,(simpleTensorOrder_eq_one_iff k X).mpr e] at dv
  exact Nat.prime_two.not_dvd_one dv

end CatLib
