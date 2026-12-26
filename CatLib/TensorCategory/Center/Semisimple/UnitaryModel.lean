/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Center.Semisimple.Induction.Modular
public import CatLib.TensorCategory.Center.Semisimple.SquaredDimension
public import CatLib.TensorCategory.Center.Semisimple.UnitaryHalfBraiding
public import CatLib.FusionCategory.Unitarity.Spherical.InducedModel
public import CatLib.FusionCategory.Unitarity.Spherical.SmallModel

@[expose] public section
open CatLib.TensorCategory (globalDim)
attribute [local instance] CatLib.FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false
open CatLib
/-! # The Drinfeld centre of a unitary fusion category is unitary -/

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace CatLib.FusionCategory

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [IsFusionCategory ℂ C]

namespace Center
open CategoryTheory.Center

variable {U : MonoidalUnitaryStructure C}

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [IsFusionCategory ℂ C] in
theorem isUnitaryBraided_tensorUnit : IsUnitaryBraided U (𝟙_ (Center C)) := fun W => by
  let := U.toDaggerCategory
  have := U.toUnitaryMonoidalCategory
  show U.dagger ((λ_ W).hom ≫ (ρ_ W).inv) = (ρ_ W).hom ≫ (λ_ W).inv
  rw [U.dagger_comp, UnitaryMonoidalCategory.dagger_leftUnitor, ← UnitaryMonoidalCategory.dagger_rightUnitor, U.dagger_dagger]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [IsFusionCategory ℂ C] in
theorem IsUnitaryBraided.tensor {X Y : Center C} (hX : IsUnitaryBraided U X)
    (hY : IsUnitaryBraided U Y) : IsUnitaryBraided U (X ⊗ Y) := fun W => by
  let := U.toDaggerCategory
  have := U.toUnitaryMonoidalCategory
  have hα : ∀ A B D : C, U.dagger (α_ A B D).inv = (α_ A B D).hom := fun A B D => by
    rw [← UnitaryMonoidalCategory.dagger_associator, U.dagger_dagger]
  show U.dagger ((α_ X.1 Y.1 W).hom ≫ X.1 ◁ (Y.2.β W).hom ≫ (α_ X.1 W Y.1).inv ≫
      (X.2.β W).hom ▷ Y.1 ≫ (α_ W X.1 Y.1).hom) =
    ((((α_ W X.1 Y.1).inv ≫ (X.2.β W).inv ▷ Y.1) ≫ (α_ X.1 W Y.1).hom) ≫
      X.1 ◁ (Y.2.β W).inv) ≫ (α_ X.1 Y.1 W).inv
  simp only [U.dagger_comp, UnitaryMonoidalCategory.dagger_whiskerLeft, UnitaryMonoidalCategory.dagger_whiskerRight, UnitaryMonoidalCategory.dagger_associator, hα,
    hX W, hY W, Category.assoc]

/-- The adjoint of a morphism between objects with unitary half-braidings. -/
def adjointHom {X Y : Center C} (hX : IsUnitaryBraided U X) (hY : IsUnitaryBraided U Y)
    (f : X ⟶ Y) : Y ⟶ X where
  f := U.dagger f.f
  comm W := by
    let := U.toDaggerCategory
    have := U.toUnitaryMonoidalCategory
    have h := congrArg U.dagger (f.comm W)
    simp only [U.dagger_comp, UnitaryMonoidalCategory.dagger_whiskerLeft, UnitaryMonoidalCategory.dagger_whiskerRight, hX W, hY W] at h
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv] at h
    exact h

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [IsFusionCategory ℂ C] in
@[simp]
theorem adjointHom_f {X Y : Center C} (hX : IsUnitaryBraided U X)
    (hY : IsUnitaryBraided U Y) (f : X ⟶ Y) : (adjointHom hX hY f).f = U.dagger f.f :=
  rfl

variable [PivotalStructure C] [TraceSpherical C]

/-- The centre of a spherical fusion category with positive dimensions has positive dimensions, for
the inherited ribbon structure. -/
theorem hasPositiveDimensions [IsFusionCategory ℂ (Center C)]
    (hpos : HasPositiveDimensions C) (h : IsNondegenerateSpherical C) :
    letI := ribbonCategory h
    letI : PivotalStructure (Center C) := ChosenRibbon.pivotalCategory
    HasPositiveDimensions (Center C) := by
  let R := ribbonCategory h
  let PZ : PivotalStructure (Center C) := ChosenRibbon.pivotalCategory
  have hq : ∀ Z : Center C, qdim ℂ Z = qdim ℂ Z.1 := fun Z => by
    refine Eq.trans ?_ (qdim_center (k := ℂ) Z)
    rw [show PZ = _ from ribbonCategory_pivotalCategory h]
  intro Z _
  have := IsMultifusionCategory.schur ℂ (C := C)
  obtain ⟨n, g, b, hg, ⟨hb⟩, ⟨i⟩⟩ := HasSimpleBiproducts.decompose Z.1
  choose d hd hdim' using fun a => hpos (g a) (hg a)
  have hr : qdim ℂ Z = ((∑ a, d a : ℝ) : ℂ) := by
    rw [hq]
    refine HasScalarEnd.endScalar_eq_iff.2 ?_
    rw [catDim_congr i, ← catTrace_id, ← IsBilimit.total hb, Complex.ofReal_sum,
      Finset.sum_smul]
    refine (map_sum (AddMonoidHom.mk' (fun f : b.pt ⟶ b.pt => ChosenPivotal.leftTrace f) ChosenPivotal.leftTrace_add) _
      _).trans (Finset.sum_congr rfl fun a _ => ?_)
    show ChosenPivotal.leftTrace (b.π a ≫ b.ι a) = _
    rw [ChosenPivotal.leftTrace_comp_comm, Bicone.ι_π, dite_eq_left rfl, eqToHom_refl, catTrace_id]
    exact hdim' a
  refine ⟨∑ a, d a, ?_, ?_⟩
  · refine lt_of_le_of_ne (Finset.sum_nonneg fun a _ => (hd a).le) fun h0 => ?_
    exact qdim_simple_ne_zero (k := ℂ) Z (by rw [hr, ← h0, Complex.ofReal_zero])
  · rw [← hr]
    exact (HasScalarEnd.smul_id _).symm

/-- The centre of a unitary spherical fusion category with positive dimensions is braided
equivalent to a unitary modular category with positive dimensions. -/
theorem exists_unitaryModel (hU : U.IsPositiveDefinite) (hpos : HasPositiveDimensions C) :
    ∃ (P : Type u) (_ : Category.{v} P) (_ : Abelian P) (_ : Linear ℂ P) (_ : MonoidalCategory P)
      (_ : MonoidalPreadditive P) (_ : MonoidalLinear ℂ P) (_ : RigidCategory P)
      (_ : BraidedCategory P) (_ : RibbonStructure P)
      (E : Center C ⥤ P) (_ : E.Braided) (_ : E.Additive) (_ : E.Linear ℂ),
      E.IsEquivalence ∧ IsModularCategory ℂ P ∧ HasPositiveDimensions P ∧ IsUnitary P := by
  let := U.toDaggerCategory
  have := U.toUnitaryMonoidalCategory
  classical
  have := FiniteAbelianCategory.finite_simples (k := ℂ) (C := C)
  have hdim : globalDim ℂ C ≠ 0 := globalDim_ne_zero_of_charZero ℂ
  have hF := isFusionCategory_of_globalDim_ne_zero (k := ℂ) (C := C) hdim
  have := FiniteAbelianCategory.finite_simples (C := Center C) ℂ
  have h := isNondegenerateSpherical_of_isFusionCategory ℂ (C := C)
  let R := ribbonCategory h
  let PZ : PivotalStructure (Center C) := ChosenRibbon.pivotalCategory
  have : TraceSpherical (Center C) := ChosenRibbon.isSpherical
  have hne : globalDim ℂ (Center C) ≠ 0 := by
    rw [globalDim_eq_sq]; exact pow_ne_zero 2 hdim
  have hM : IsModularCategory ℂ (Center C) :=
    ⟨fun {_} => (isUnit_sMatrix_iff ℂ).2 ⟨by rwa [← globalDim_eq_sum_qdim_sq],
      hasTrivialMuegerCentre (k := ℂ)⟩⟩
  have hposZ : HasPositiveDimensions (Center C) := hasPositiveDimensions hpos h
  -- the objects with unitary half-braidings
  let O := {X : Center C // IsUnitaryBraided U X}
  let π : O → Center C := Subtype.val
  obtain ⟨M, _, _, _, _, _, _, _, _, _, hMmod, _, F, _, _, _, hFe, hFr, hMU⟩ :=
    exists_inducedModel_isUnitary hM π
      (fun X => by
        obtain ⟨Y, hY, hi⟩ := exists_iso_isUnitaryBraided U hU hpos X
        exact ⟨⟨Y, hY⟩, hi⟩)
      ⟨𝟙_ _, isUnitaryBraided_tensorUnit⟩ (Iso.refl _)
      (fun p q => ⟨p.1 ⊗ q.1, p.2.tensor q.2⟩) (fun p q => Iso.refl (p.1 ⊗ q.1))
      (fun p q f => adjointHom p.2 q.2 f)
      (fun p q r f g => Center.Hom.ext (by simp [π, U.dagger_comp]))
      (fun p q f => Center.Hom.ext (by simp [π, U.dagger_dagger]))
      (fun p q f g => Center.Hom.ext (by simp [π, U.add]))
      (fun p q z f => Center.Hom.ext (by simp [π, U.smul]))
      (fun p q f h => Center.Hom.ext (U.eq_zero_of_dagger_comp_self f.f (congrArg (·.f) h)))
      (fun p q p' q' f g => Center.Hom.ext (by simp [π, U.tensor_dagger]))
      (fun p q r => Center.Hom.ext (by simp [π, UnitaryMonoidalCategory.dagger_associator]))
      (fun p => Center.Hom.ext (by simp [π, UnitaryMonoidalCategory.dagger_leftUnitor]))
      (fun p => Center.Hom.ext (by simp [π, UnitaryMonoidalCategory.dagger_rightUnitor]))
      (fun p q => Center.Hom.ext <| by
        have hinv : (β_ p.1 q.1).inv.f = (p.1.2.β q.1.1).inv :=
          Iso.inv_ext' (f := p.1.2.β q.1.1) (g := (β_ p.1 q.1).inv.f)
            (congrArg (fun t => t.f) (β_ p.1 q.1).hom_inv_id)
        simpa [π, hinv, Center.braiding_hom_f] using! p.2 q.1.1)
  let _ : F.Braided := hFr.braided
  have hposM : HasPositiveDimensions M := fun X _ => by
    obtain ⟨r, hr, he⟩ := hposZ (F.obj X) (simple_obj F X)
    refine ⟨r, hr, F.map_injective ?_⟩
    rw [← cancel_epi (Functor.LaxMonoidal.ε F), ← cancel_mono (Functor.OplaxMonoidal.η F),
      Category.assoc, hFr.map_catDim X]
    refine he.trans ?_
    rw [Functor.map_smul, CategoryTheory.Functor.map_id, Linear.comp_smul, Category.comp_id,
      Linear.smul_comp, Functor.Monoidal.ε_η]
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, E, _, _, _, hE, hmod, hposP, hP⟩ :=
    exists_smallModel_isUnitary.{u, v} hMU
  obtain ⟨G, _, _, _, _, -⟩ :=
    exists_braidedEquivalenceUnder_symm ℂ (ι := 𝟭 M) F F.leftUnitor
  exact ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, G ⋙ E, inferInstance,
    inferInstance, inferInstance, inferInstance, hmod hMmod, hposP hposM, hP⟩

end Center

end CatLib.FusionCategory

end
