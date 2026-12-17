/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:31:29 +08:00
-/
module

public import CatLib.FusionCategory.Witt.Fermion
public import CatLib.FusionCategory.Witt.DimensionFour
public import CatLib.FusionCategory.Witt.ChargeInvariant

/-! # Dimension-four categories with a fermion

The Witt sum of two such categories has a dimension-four representative
with a fermion, by condensing their diagonal boson. In particular, among
pseudo-unitary categories of dimension four containing a fermion, the
positive central charge determines the Witt class.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {X Y Z : Model ℂ} {a b : ℂ}

theorem Model.HasFermion.reverse (hf : X.HasFermion) : X.reverse.HasFermion := by
  obtain ⟨f, hf⟩ := hf
  refine ⟨f, hf.square, ?_⟩
  change (β_ f f).inv = -𝟙 _
  apply (cancel_mono (β_ f f).hom).mp
  rw [Iso.inv_hom_id, hf.crossing]
  simp

/-- Dimension four, a fermion, and a positive ribbon of phase `a`. -/
structure FermionicFour (X : Model ℂ) (a : ℂ) : Prop where
  fermion : X.HasFermion
  dim : fusionGlobalFPDim (C := X.C) ℂ = 4
  ribbon : ∃ r : RibbonStructure X.C, PositiveRibbon r ∧
    ∀ [Fintype (SimpleClass X.C)], multiplicativeCentralCharge r = a

namespace FermionicFour

theorem of_ribbon [i : Fintype (SimpleClass X.C)] {r : RibbonStructure X.C}
    (f : X.HasFermion) (d : fusionGlobalFPDim (C := X.C) ℂ = 4)
    (hr : PositiveRibbon r) (e : multiplicativeCentralCharge r = a) :
    FermionicFour X a := by
  refine ⟨f, d, r, hr, ?_⟩
  intro j
  cases Subsingleton.elim j i
  exact e

theorem pu (x : FermionicFour X a) : IsPseudoUnitary X.C := by
  obtain ⟨r,hr,_⟩ := x.ribbon
  exact pseudoUnitary_iff_positiveRibbon.mpr ⟨r,hr⟩

theorem class_zero (x : FermionicFour X 1) : classOf X = 0 := by
  let := SimpleClass.fintype ℂ X.C
  obtain ⟨r,hr,e⟩ := x.ribbon
  exact class_zero_of_charge_one_of_four (X := X) hr e x.dim

private theorem condense (Z : Model ℂ) (A : Z.C) [MonObj A]
    (h : IsConnectedEtaleAlgebraObject ℂ A) (dA : fusionFPDim ℂ A = 2)
    {f : Z.C} (hf : IsFermion f) (c : Centralizes f A)
    (d : fusionGlobalFPDim (C := Z.C) ℂ = 16)
    [Fintype (SimpleClass Z.C)] {r : RibbonStructure Z.C}
    (hr : PositiveRibbon r) (e : multiplicativeCentralCharge r = a) :
    FermionicFour (Z.condense A h) a := by
  let := h.1.1
  let := LocalModules.braidedFusion ℂ A h
  let := (LocalModules.braidedFusion ℂ A h).rigid
  refine ⟨Z.condense_fermion A h hf c, ?_, ?_⟩
  · change fusionGlobalFPDim (C := LocalModules A) ℂ = _
    rw [LocalModules.globalFPDim ℂ A h Z.nd, d, dA]
    norm_num
  · refine ⟨LocalModules.ribbon ℂ A h r (hr.twist_eq_id h), LocalModules.positiveRibbon A h hr, ?_⟩
    intro i
    exact (charge_local (X := Z) A h hr).trans e

private theorem of_product (p : Product X Y Z) (x : X.HasFermion) (y : Y.HasFermion)
    (dx : fusionGlobalFPDim (C := X.C) ℂ = 4) (dy : fusionGlobalFPDim (C := Y.C) ℂ = 4)
    [Fintype (SimpleClass Z.C)] {r : RibbonStructure Z.C} (hr : PositiveRibbon r)
    (e : multiplicativeCentralCharge r = a) :
    ∃ W : Model ℂ, FermionicFour W a ∧ classOf W = classOf X + classOf Y := by
  let := FusionCategory.simpleUnit (C := Z.C) ℂ
  obtain ⟨f,hf⟩ := x
  obtain ⟨g,hg⟩ := y
  let J := p.F.obj f ⊗ p.G.obj g
  have l := hf.map p.F
  have m := hg.map p.G
  have c := (p.centralizer _).mp (p.G.obj_mem_essImage g) f
  obtain ⟨s⟩ := l.tensor_square m
  have t := l.boson m c
  have inv : IsTensorInvertible J := ⟨J, ⟨s⟩, ⟨s⟩⟩
  let : Simple J := inv.simple
  let A := (𝟙_ Z.C) ⊞ J
  let := BosonAlgebra.algebra s t
  have h : IsConnectedEtaleAlgebraObject ℂ A :=
    BosonAlgebra.connectedEtale s t (p.ne_unit_of_fermions hf hg)
  refine ⟨Z.condense A h, condense Z A h ?_ l (l.centralizes_algebra c) ?_ hr e,
    (condensation Z A h).symm.trans p.add.symm⟩
  · have u : fusionFPDim ℂ J = 1 := (fusionFPDim_iso ℂ (SimpleClass.repOfIso J)).symm.trans
      (fusionFPDim_rep_of_invertible ℂ (.of J) (inv.of_iso (SimpleClass.repOfIso J).symm))
    have v : fusionFPDim ℂ A = fusionFPDim ℂ (𝟙_ Z.C) + fusionFPDim ℂ J :=
      fusionFPDim_bicone ℂ (BinaryBiproduct.bicone (𝟙_ Z.C) J) biprod.total
    rw [v, u, fusionFPDim_unit]
    norm_num
  · rw [← p.globalFPDim, dx, dy]
    norm_num

/-- Condensing the diagonal boson gives a dimension-four representative of the sum. -/
theorem add (x : FermionicFour X a) (y : FermionicFour Y b) :
    ∃ W : Model ℂ, FermionicFour W (a * b) ∧ classOf W = classOf X + classOf Y := by
  suffices ∀ Z : Model ℂ, Product X Y Z →
      ∃ W : Model ℂ, FermionicFour W (a * b) ∧ classOf W = classOf X + classOf Y from
    this _ (X.tensorProduct Y)
  intro Z p
  let := SimpleClass.fintype ℂ X.C
  let := SimpleClass.fintype ℂ Y.C
  let := SimpleClass.fintype ℂ Z.C
  obtain ⟨r,hr,er⟩ := x.ribbon
  obtain ⟨s,hs,es⟩ := y.ribbon
  obtain ⟨t,ht⟩ := pseudoUnitary_iff_positiveRibbon.mp (p.pseudoUnitary x.pu y.pu)
  exact of_product p x.fermion y.fermion x.dim y.dim ht
    ((p.charge_mul hr hs ht).trans (congrArg₂ (· * ·) er es))

/-- Within this family central charge is a complete invariant of the Witt class. -/
theorem class_eq (x : FermionicFour X a) (y : FermionicFour Y a) :
    classOf X = classOf Y := by
  suffices ∀ Z : Model ℂ, Product X Y.reverse Z → classOf X = classOf Y from
    this _ (X.tensorProduct Y.reverse)
  intro Z p
  let := SimpleClass.fintype ℂ X.C
  let := SimpleClass.fintype ℂ Y.C
  let := SimpleClass.fintype ℂ Z.C
  obtain ⟨r,hr,er⟩ := x.ribbon
  obtain ⟨s,hs,es⟩ := y.ribbon
  obtain ⟨t,ht⟩ := pseudoUnitary_iff_positiveRibbon.mp (p.pseudoUnitary x.pu y.pu)
  have m := multiplicativeCentralCharge_norm s (s.isModular_iff_isMugerNondegenerate.mpr Y.nd)
  have e : multiplicativeCentralCharge t = 1 := by
    rw [charge_mul_conj p hr hs ht, ← Complex.inv_eq_conj m, er, ← es,
      mul_inv_cancel₀ (norm_ne_zero_iff.mp (m.trans_ne one_ne_zero))]
  obtain ⟨W,w,eq⟩ := of_product p x.fermion y.fermion.reverse x.dim y.dim ht e
  rw [w.class_zero, reverse_class, ← sub_eq_add_neg] at eq
  exact sub_eq_zero.mp eq.symm

end FermionicFour

theorem class_eq_of_fermion [Fintype (SimpleClass X.C)] [Fintype (SimpleClass Y.C)]
    {r : RibbonStructure X.C} {s : RibbonStructure Y.C}
    (x : X.HasFermion) (y : Y.HasFermion)
    (dx : fusionGlobalFPDim (C := X.C) ℂ = 4) (dy : fusionGlobalFPDim (C := Y.C) ℂ = 4)
    (hr : PositiveRibbon r) (hs : PositiveRibbon s)
    (h : multiplicativeCentralCharge r = multiplicativeCentralCharge s) :
    classOf X = classOf Y :=
  (FermionicFour.of_ribbon x dx hr h).class_eq (FermionicFour.of_ribbon y dy hs rfl)

end CatLib.Witt
