/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Graded vector spaces in the matrix model: cohomologous cocycles give tensor equivalent
categories.
-/
public import CatLib.GroupTheory.AssociatorCoboundary
public import CatLib.Models.GradedVec.Scalar.CharacterPivotal
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import CatLib.TensorCategory.Functor.Equivalence.Laws
public import CatLib.Models.GradedVec.Scalar
public import Mathlib.CategoryTheory.Monoidal.Functor

@[expose] public section
/-! # Cohomologous cocycles give tensor equivalent categories `Vec_G^ω` -/

namespace CatLib.TensorCategory

namespace VecG

universe u v

open CategoryTheory MonoidalCategory

section Cohomologous

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  {ω : CatLib.associatorCocycles G kˣ} (ω' : CatLib.associatorCocycles G kˣ)

/-- The same basis, read as an object of the category of another cocycle. -/
abbrev relabelObj (X : VecG k ω) : VecG k ω' := Obj.of k ω' X.ι X.deg

/-- The same matrix, read as a morphism of the category of another cocycle. -/
def relabelMap {X Y : VecG k ω} (f : X ⟶ Y) : relabelObj ω' X ⟶ relabelObj ω' Y :=
  ofMat (X := relabelObj ω' X) (Y := relabelObj ω' Y) (mat f) (preservesDeg_mat f)

/-- Relabelling a morphism does not change its matrix. -/
theorem mat_relabelMap {X Y : VecG k ω} (f : X ⟶ Y) : mat (relabelMap ω' f) = mat f := rfl

/-- A degree-preserving bijection of bases stays degree-preserving after relabelling. -/
theorem degPreserving_relabel {X Y : VecG k ω} {e : X.ι ≃ Y.ι}
    (he : Obj.DegPreserving X Y e) :
    Obj.DegPreserving (relabelObj ω' X) (relabelObj ω' Y) e := he

/-- Relabelling a monomial morphism gives the monomial morphism with the same bijection and
the same scalars. -/
theorem relabelMap_mono {X Y : VecG k ω} (e : X.ι ≃ Y.ι) (he : Obj.DegPreserving X Y e)
    (s : X.ι → k) :
    relabelMap ω' (mono e he s) =
      mono (X := relabelObj ω' X) (Y := relabelObj ω' Y) e (degPreserving_relabel ω' he) s :=
  rfl

/-- Reading every basis and every matrix in the category of another cocycle, as a functor. -/
def relabel : VecG k ω ⥤ VecG k ω' where
  obj := relabelObj ω'
  map f := relabelMap ω' f
  map_id _ := rfl
  map_comp _ _ := rfl

variable {ω'} (ψ : G → G → kˣ)

/-- The identity of pairs of basis vectors preserves degrees between the tensor product of
the relabelled objects and the relabelled tensor product. -/
theorem degPreserving_tensorator (X Y : VecG k ω) :
    Obj.DegPreserving (relabelObj ω' X ⊗ relabelObj ω' Y) (relabelObj ω' (X ⊗ Y))
      (Equiv.refl (X.ι × Y.ι)) :=
  fun _ => rfl

/-- The identity of the one-point basis preserves degrees between the unit object and the
relabelled unit object. -/
theorem degPreserving_unitComparison :
    Obj.DegPreserving (𝟙_ (VecG k ω')) (relabelObj ω' (𝟙_ (VecG k ω))) (Equiv.refl PUnit) :=
  fun _ => rfl

/-- The tensorator of the relabelling: the scalar `ψ g h` on `δ_g ⊗ δ_h`. -/
def tensorator (X Y : VecG k ω) :
    relabelObj ω' X ⊗ relabelObj ω' Y ≅ relabelObj ω' (X ⊗ Y) :=
  monoIso (Equiv.refl (X.ι × Y.ι)) (degPreserving_tensorator X Y)
    (fun p => ψ (X.deg p.1) (Y.deg p.2))

/-- The unit comparison of the relabelling: the scalar `(ψ 1 1)⁻¹`. -/
def unitComparison : 𝟙_ (VecG k ω') ≅ relabelObj ω' (𝟙_ (VecG k ω)) :=
  monoIso (Equiv.refl PUnit) degPreserving_unitComparison (fun _ => (ψ 1 1)⁻¹)

/-- The tensorator is the monomial morphism of the identity bijection with scalars
`ψ g h`. -/
theorem tensorator_hom (X Y : VecG k ω) :
    (tensorator (ω' := ω') ψ X Y).hom =
      mono (X := relabelObj ω' X ⊗ relabelObj ω' Y) (Y := relabelObj ω' (X ⊗ Y))
        (Equiv.refl (X.ι × Y.ι)) (degPreserving_tensorator X Y)
        (fun p => (ψ (X.deg p.1) (Y.deg p.2) : k)) := rfl

/-- The unit comparison is the monomial morphism of the identity bijection with scalar
`(ψ 1 1)⁻¹`. -/
theorem unitComparison_hom :
    (unitComparison (ω := ω) (ω' := ω') ψ).hom =
      mono (X := 𝟙_ (VecG k ω')) (Y := relabelObj ω' (𝟙_ (VecG k ω)))
        (Equiv.refl PUnit) degPreserving_unitComparison
        (fun _ => (((ψ 1 1)⁻¹ : kˣ) : k)) := rfl

/-- The tensorator is natural in its first argument. -/
theorem tensorator_natural_left {X Y : VecG k ω} (f : X ⟶ Y) (Z : VecG k ω) :
    relabelMap ω' f ▷ relabelObj ω' Z ≫ (tensorator ψ Y Z).hom =
      (tensorator ψ X Z).hom ≫ relabelMap ω' (f ▷ Z) := by
  apply hom_ext
  rintro ⟨i, j⟩ ⟨i', j'⟩
  rw [tensorator_hom, tensorator_hom, mat_comp_mono, mat_mono_comp, mat_whiskerRight,
    mat_relabelMap, mat_relabelMap, mat_whiskerRight]
  change (if j = j' then mat f i i' else 0) * (ψ (Y.deg i') (Z.deg j') : k) =
    (ψ (X.deg i) (Z.deg j) : k) * (if j = j' then mat f i i' else 0)
  by_cases hj : j = j'
  · by_cases hi : X.deg i = Y.deg i'
    · rw [ite_eq_left hj, hi, hj, mul_comm]
    · rw [ite_eq_left hj, mat_eq_zero f hi, zero_mul, mul_zero]
  · rw [ite_eq_right hj, zero_mul, mul_zero]

/-- The tensorator is natural in its second argument. -/
theorem tensorator_natural_right (Z : VecG k ω) {X Y : VecG k ω} (f : X ⟶ Y) :
    relabelObj ω' Z ◁ relabelMap ω' f ≫ (tensorator ψ Z Y).hom =
      (tensorator ψ Z X).hom ≫ relabelMap ω' (Z ◁ f) := by
  apply hom_ext
  rintro ⟨i, j⟩ ⟨i', j'⟩
  rw [tensorator_hom, tensorator_hom, mat_comp_mono, mat_mono_comp, mat_whiskerLeft,
    mat_relabelMap, mat_relabelMap, mat_whiskerLeft]
  change (if i = i' then mat f j j' else 0) * (ψ (Z.deg i') (Y.deg j') : k) =
    (ψ (Z.deg i) (X.deg j) : k) * (if i = i' then mat f j j' else 0)
  by_cases hi : i = i'
  · by_cases hj : X.deg j = Y.deg j'
    · rw [ite_eq_left hi, hj, hi, mul_comm]
    · rw [ite_eq_left hi, mat_eq_zero f hj, zero_mul, mul_zero]
  · rw [ite_eq_right hi, zero_mul, mul_zero]

variable (h : IsAssociatorGauge ω.val ω'.val ψ)

include h

/-- The tensorator carries the associator of `ω` to the associator of `ω'` when the two
cocycles differ by the coboundary of `ψ`. -/
theorem tensorator_associativity (X Y Z : VecG k ω) :
    (tensorator (ω' := ω') ψ X Y).hom ▷ relabelObj ω' Z ≫ (tensorator ψ (X ⊗ Y) Z).hom ≫
        relabelMap ω' (α_ X Y Z).hom =
      (α_ (relabelObj ω' X) (relabelObj ω' Y) (relabelObj ω' Z)).hom ≫
        relabelObj ω' X ◁ (tensorator ψ Y Z).hom ≫ (tensorator ψ X (Y ⊗ Z)).hom := by
  rw [tensorator_hom, tensorator_hom, tensorator_hom, tensorator_hom, associator_hom_eq,
    associator_hom_eq, relabelMap_mono, mono_whiskerRight, whiskerLeft_mono,
    mono_comp_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono]
  refine mono_congr (fun _ => rfl) ?_
  rintro ⟨⟨i, j⟩, l⟩
  have h' := congrArg (fun x : kˣ => (x : k)) (h.coherence (X.deg i) (Y.deg j) (Z.deg l))
  simp only [Units.val_mul] at h'
  change (ψ (X.deg i) (Y.deg j) : k) * ((ψ (X.deg i * Y.deg j) (Z.deg l) : k) *
      (ω.1 (X.deg i) (Y.deg j) (Z.deg l) : k)) =
    (ω'.1 (X.deg i) (Y.deg j) (Z.deg l) : k) * ((ψ (Y.deg j) (Z.deg l) : k) *
      (ψ (X.deg i) (Y.deg j * Z.deg l) : k))
  simpa only [mul_assoc] using h'

/-- The tensorator and the unit comparison carry the left unitor of `ω` to the left unitor of
`ω'`. -/
theorem tensorator_left_unitality (X : VecG k ω) :
    (λ_ (relabelObj ω' X)).hom =
      (unitComparison (ω := ω) ψ).hom ▷ relabelObj ω' X ≫
        (tensorator ψ (𝟙_ (VecG k ω)) X).hom ≫ relabelMap ω' (λ_ X).hom := by
  rw [tensorator_hom, unitComparison_hom, leftUnitor_hom_eq, leftUnitor_hom_eq,
    relabelMap_mono, mono_whiskerRight, mono_comp_mono, mono_comp_mono]
  refine mono_congr (fun _ => rfl) ?_
  rintro ⟨u, i⟩
  have eq := congrArg Units.val (h.left_unit (X.deg i))
  simp only [Units.val_mul, mul_assoc] at eq
  exact eq

/-- The tensorator and the unit comparison carry the right unitor of `ω` to the right unitor
of `ω'`. -/
theorem tensorator_right_unitality (X : VecG k ω) :
    (ρ_ (relabelObj ω' X)).hom =
      relabelObj ω' X ◁ (unitComparison (ω := ω) ψ).hom ≫
        (tensorator ψ X (𝟙_ (VecG k ω))).hom ≫ relabelMap ω' (ρ_ X).hom := by
  rw [tensorator_hom, unitComparison_hom, rightUnitor_hom_eq, rightUnitor_hom_eq,
    relabelMap_mono, whiskerLeft_mono, mono_comp_mono, mono_comp_mono]
  refine mono_congr (fun _ => rfl) ?_
  rintro ⟨i, u⟩
  have eq := congrArg Units.val (h.right_unit (X.deg i))
  simp only [Units.val_mul, mul_assoc] at eq
  exact eq

/-- The monoidal structure of the relabelling functor for cocycles that differ by the
coboundary of `ψ`: the tensorator is the scalar `ψ g h` on `δ_g ⊗ δ_h` and the unit
comparison is the scalar `(ψ 1 1)⁻¹`. -/
@[instance_reducible]
def relabelMonoidal : (relabel (ω := ω) ω').Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := unitComparison ψ
      μIso := tensorator ψ
      μIso_hom_natural_left := fun f Z => tensorator_natural_left ψ f Z
      μIso_hom_natural_right := fun Z f => tensorator_natural_right ψ Z f
      associativity := tensorator_associativity ψ h
      left_unitality := tensorator_left_unitality ψ h
      right_unitality := tensorator_right_unitality ψ h }

omit h

/-- The relabelling functor is an equivalence of categories. -/
instance relabel_isEquivalence : (relabel (ω := ω) ω').IsEquivalence where
  faithful := ⟨fun {_ _} _ _ hfg => hom_ext fun i j =>
    congrFun (congrFun (congrArg mat hfg) i) j⟩
  full := ⟨fun {X Y} g => ⟨ofMat (X := X) (Y := Y) (mat g) (preservesDeg_mat g), rfl⟩⟩
  essSurj := ⟨fun Y => ⟨relabelObj ω Y, ⟨Iso.refl Y⟩⟩⟩

/-- The relabelling functor is additive. -/
instance relabel_additive : (relabel (ω := ω) ω').Additive where
  map_add := rfl

/-- The relabelling functor is linear. -/
instance relabel_linear : (relabel (ω := ω) ω').Linear k where
  map_smul _ _ := rfl

/-- Change basis by the same scalar on all vectors of a given degree. -/
def rescale (ω' : CatLib.associatorCocycles G kˣ) (c : G → kˣ) :
    relabel (ω := ω) ω' ≅ relabel ω' :=
  NatIso.ofComponents (fun X => characterAut c (relabelObj ω' X))
    (fun f => characterAut_hom_naturality c (relabelMap ω' f))

set_option backward.isDefEq.respectTransparency false
theorem rescale_app (c : G → kˣ) (X : VecG k ω) :
    (rescale (ω := ω) ω' c).hom.app X =
      (monoIso (X := relabelObj ω' X) (Y := relabelObj ω' X)
        (Equiv.refl X.ι) (fun _ => rfl) (fun i => c (X.deg i))).hom := rfl

variable {ψ χ : G → G → kˣ}

/-- A coboundary between two gauges gives a monoidal comparison. -/
theorem rescale_isMonoidal (h : IsAssociatorGauge ω.val ω'.val ψ) (t : IsAssociatorGauge ω.val ω'.val χ)
    (c : G → kˣ) (e : ∀ a b, ψ a b * c (a*b) = c a * c b * χ a b) :
    @NatTrans.IsMonoidal _ _ _ _ _ _ _ _ (rescale (ω := ω) ω' c).hom
      (relabelMonoidal ψ h).toLaxMonoidal (relabelMonoidal χ t).toLaxMonoidal := by
  refine @NatTrans.IsMonoidal.mk _ _ _ _ _ _ _ _ (rescale (ω := ω) ω' c).hom
    (relabelMonoidal ψ h).toLaxMonoidal (relabelMonoidal χ t).toLaxMonoidal ?_ ?_
  · change (unitComparison (ω := ω) (ω' := ω') ψ).hom ≫
      (rescale (ω := ω) ω' c).hom.app (𝟙_ (VecG k ω)) = (unitComparison χ).hom
    rw [rescale_app, unitComparison_hom, monoIso_hom, unitComparison_hom, mono_comp_mono]
    refine mono_congr (fun _ => rfl) fun _ => ?_
    have a := e 1 1
    rw [one_mul, mul_assoc, mul_comm (ψ 1 1), mul_right_inj] at a
    have hu : (ψ 1 1)⁻¹ * c 1 = (χ 1 1)⁻¹ := by
      rw [a, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    exact congrArg Units.val hu
  · intro X Y
    change (tensorator (ω' := ω') ψ X Y).hom ≫ (rescale (ω := ω) ω' c).hom.app (X ⊗ Y) =
      ((rescale (ω := ω) ω' c).hom.app X ⊗ₘ (rescale (ω := ω) ω' c).hom.app Y) ≫ (tensorator χ X Y).hom
    rw [rescale_app, rescale_app, rescale_app, tensorator_hom, tensorator_hom,
      monoIso_hom, monoIso_hom, monoIso_hom,
      tensorHom_mono, mono_comp_mono, mono_comp_mono]
    exact mono_congr (fun _ => rfl) fun p =>
      congrArg Units.val (e (X.deg p.1) (Y.deg p.2))

end Cohomologous

end VecG

end CatLib.TensorCategory
