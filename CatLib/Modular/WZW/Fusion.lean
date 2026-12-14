module

public import CatLib.Modular.WZW.Tilting
public import CatLib.Modular.WZW.Verlinde
public import CatLib.Modular.VerlindeOver
public import CatLib.Modular.AlgebraicGaussSums

/-! # The WZW structure constants as tensor multiplicities

A ribbon fusion category with a vacuum-preserving labelling and the
scaled Hopf-link formula realizes the WZW character basis. This gives
the actual ranks of the intertwiner spaces, positivity, quantum dimensions
and dual labels. For the tilting quotient all the inputs are expressed in
the original category, before dividing out negligible morphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory CategoryTheory.Limits MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

namespace DynkinType
variable (t : DynkinType) (k : ℕ)
  {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
  (r : RibbonStructure C) (e : Weight t k ≃ SimpleClass C)
  (unit : e (Weight.vacuum t k) = fusionUnitClass ℂ)
  (s : ℂ) (link : ∀ i j, s * r.sMatrix ℂ (e i) (e j) = t.normalizedS k i j)

include unit link

/-- Dividing a Hopf-link row by the dimension of its fixed label gives
the corresponding character of the WZW basis. -/
theorem characterBasis_categorical (i x : Weight t k) :
    t.characterBasis k i x =
      r.sMatrix ℂ (e x) (e i) / ribbonSimpleDimensionOver ℂ r (e x) := by
  have hs : s ≠ 0 := left_ne_zero_of_mul
    ((link (Weight.vacuum t k) x).symm ▸ t.normalizedS_vacuum_ne_zero k x :
      s * r.sMatrix ℂ (e (Weight.vacuum t k)) (e x) ≠ 0)
  rw [t.characterBasis_apply, t.character_alcove, ← link, ← link, unit,
    sMatrix_vacuum_over, mul_div_mul_left _ _ hs, r.sMatrix_comm ℂ]

/-- The categorical dimensions agree with the Weyl sine product. -/
theorem categorical_qdim (i : Weight t k) :
    ribbonSimpleDimensionOver ℂ r (e i) = (i.qdim : ℂ) := by
  have h := t.characterBasis_categorical k r e unit s link i (Weight.vacuum t k)
  rw [t.characterBasis_apply, t.character_qdim, unit, sMatrix_vacuum_over,
    ribbonDimension_vacuum_over, div_one] at h
  exact h.symm

/-- The Hopf-link characters multiply by the actual tensor multiplicities. -/
theorem categorical_product (i j : Weight t k) :
    t.characterBasis k i * t.characterBasis k j =
      ∑ l, (fusionMultiplicity ℂ (e i).rep (e j).rep (e l).rep : ℂ) • t.characterBasis k l := by
  let := Fintype.ofEquiv (Weight t k) e
  funext x
  simp only [Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    t.characterBasis_categorical k r e unit s link]
  rw [div_mul_div_comm, sMatrix_product_over, Finset.sum_div]
  have nz := ribbonSimpleDimensionOver_ne_zero ℂ r (e x)
  refine Fintype.sum_equiv e.symm _ _ fun l => ?_
  rw [e.apply_symm_apply]
  field_simp

/-- The complex Verlinde coefficient is the rank of the simple
intertwiner space. No nonnegativity assumption on the sum is required. -/
theorem categorical_verlinde (i j l : Weight t k) :
    t.verlinde k i j l =
      (fusionMultiplicity ℂ (e i).rep (e j).rep (e l).rep : ℂ) := by
  rw [verlinde, t.categorical_product k r e unit s link, Module.Basis.repr_sum_self]

/-- The categorical dual of a simple is the charge-conjugate WZW label. -/
theorem categorical_charge (i : Weight t k) :
    e (t.charge k i) = fusionDualClass ℂ (e i) := by
  let := Fintype.ofEquiv (Weight t k) e
  have h := t.categorical_verlinde k r e unit s link (t.charge k i) i (Weight.vacuum t k)
  rw [t.verlinde_unit, t.charge_charge, ite_eq_left rfl, unit] at h
  by_contra ne
  have g := fusionMultiplicity_unit ℂ (e (t.charge k i)) (e i)
  rw [ite_eq_right ne, Int.natCast_eq_zero] at g
  rw [g, Nat.cast_zero] at h
  exact one_ne_zero h

end DynkinType

section Tilting
variable (t : DynkinType) (k : ℕ)
  {C : Type 1} [Category.{0} C] [Abelian C] [Linear ℂ C] [LocallyFinite ℂ C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {Λ : Type} {r : RibbonStructure C}
  (d : AlcoveData r Λ) [HasFiniteBiproducts d.family.FullSubcategory] [d.family.IsMonoidal]
  (h : d.Labels) (hd : ∀ {X : C}, d.tilting X → d.tilting (ᘁX) ∧ d.tilting Xᘁ)
  (e : Subtype d.inside ≃ Weight t k)
  (unit : d.T (e.symm (Weight.vacuum t k)) ≅ 𝟙_ C)
  (s : ℂ)
  (trace : ∀ i j : Subtype d.inside,
    s • (r.trace (doubleBraiding (d.T i) (d.T j)).hom).asHom =
      t.normalizedS k (e i) (e j) • 𝟙 (𝟙_ C))

include h hd unit trace

/-- An identification of the vacuum in the original tilting family identifies
its image with the tensor unit of the quotient. -/
theorem simpleEquiv_vacuum :
    letI := modularOfAlcove t k d h hd e s trace
    simpleEquiv t k d h e (Weight.vacuum t k) = fusionUnitClass ℂ := by
  let := modularOfAlcove t k d h hd e s trace
  let i := e.symm (Weight.vacuum t k)
  let Q := (r.toBraidingTwist.toPivotal.cyclicTrace ℂ).restrict d.family
  let iso : d.line h i ≅ 𝟙_ d.Quotient :=
    Q.project.mapIso (d.family.isoMk (X := ⟨d.T i, h.mem i⟩)
      (Y := 𝟙_ d.family.FullSubcategory) unit)
  let E := d.repIso h i ≪≫ iso ≪≫ (fusionUnitClassRepIso ℂ).symm
  change d.simpleEquiv h i = fusionUnitClass ℂ
  simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨E⟩

/-- Duality on the tilting quotient has the predicted effect on labels. -/
theorem simpleEquiv_charge (i : Weight t k) :
    letI := modularOfAlcove t k d h hd e s trace
    simpleEquiv t k d h e (t.charge k i) = fusionDualClass ℂ (simpleEquiv t k d h e i) := by
  let := modularOfAlcove t k d h hd e s trace
  exact t.categorical_charge k (RibbonCategory.ribbon (C := d.Quotient))
    (simpleEquiv t k d h e) (simpleEquiv_vacuum t k d h hd e unit s trace) s
    (fun x y => congrFun (congrFun (normalizedS_eq t k d h hd e s trace) x) y) i

/-- The ribbon dimension on a projected tilting line is the Weyl
quantum dimension. -/
theorem line_qdim (i : Weight t k) :
    letI := modularOfAlcove t k d h hd e s trace
    let R := RibbonCategory.ribbon (C := d.Quotient)
    (R.trace (𝟙 (d.line h (e.symm i)))).asHom = (i.qdim : ℂ) • 𝟙 (𝟙_ d.Quotient) := by
  let := modularOfAlcove t k d h hd e s trace
  let R := RibbonCategory.ribbon (C := d.Quotient)
  let f := simpleEquiv t k d h e
  have H := t.categorical_qdim k R f (simpleEquiv_vacuum t k d h hd e unit s trace)
    s (fun x y => congrFun (congrFun (normalizedS_eq t k d h hd e s trace) x) y) i
  let E := TensorCategory.unitEndEquiv (C := d.Quotient) (k := ℂ)
  have T : E.symm (R.trace (𝟙 (f i).rep)) = (i.qdim : ℂ) :=
    (ribbonTrace_id_eq_ribbonSimpleDimensionOver ℂ R _).trans H
  rw [E.symm_apply_eq] at T
  have eq : R.trace (𝟙 (d.line h (e.symm i))) = R.trace (𝟙 (f i).rep) := by
    let u : (f i).rep ≅ d.line h (e.symm i) := d.repIso h (e.symm i)
    simpa only [Category.id_comp, Iso.inv_hom_id] using
      R.trace_conjugate u (𝟙 _)
  exact congrArg End.asHom (eq.trans T)

/-- The same dimension identity holds before passing to the quotient. -/
theorem tilting_qdim (i : Weight t k) :
    (r.trace (𝟙 (d.T (e.symm i)))).asHom = (i.qdim : ℂ) • 𝟙 (𝟙_ C) := by
  let : Finite (Subtype d.inside) := Finite.of_equiv _ e.symm
  exact (d.trace_line_iff h hd (e.symm i) _).mp (line_qdim t k d h hd e unit s trace i)

/-- The WZW coefficient counts morphisms in the trace quotient between
the projected tilting lines themselves. -/
theorem verlinde_finrank (a b c : Weight t k) :
    t.verlinde k a b c =
      (Module.finrank ℂ (d.line h (e.symm c) ⟶
        d.line h (e.symm a) ⊗ d.line h (e.symm b)) : ℂ) := by
  let := modularOfAlcove t k d h hd e s trace
  let R := RibbonCategory.ribbon (C := d.Quotient)
  let f := simpleEquiv t k d h e
  have S (i j : Weight t k) : s * R.sMatrix ℂ (f i) (f j) = t.normalizedS k i j :=
    congrFun (congrFun (normalizedS_eq t k d h hd e s trace) i) j
  refine (t.categorical_verlinde k R f (simpleEquiv_vacuum t k d h hd e unit s trace)
    s S a b c).trans ?_
  exact congrArg Nat.cast (Linear.homCongr ℂ (d.repIso h (e.symm c))
    ((d.repIso h (e.symm a)) ⊗ᵢ (d.repIso h (e.symm b)))).finrank_eq

/-- Under the ambient Hopf-link formula, all Verlinde coefficients
are nonnegative integers. -/
theorem verlinde_nat (a b c : Weight t k) : ∃ n : ℕ, t.verlinde k a b c = (n : ℂ) :=
  ⟨_, verlinde_finrank t k d h hd e unit s trace a b c⟩

end Tilting
end CatLib.WZW
end
