/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Twists, ribbon structures and traces under braided monoidal functors that preserve the
twists.
-/
public import Canon.Lemmas.CategoryTheory.MonoidalDual
public import Canon.Lemmas.TensorCat.Functor.Additional
public import Canon.Lemmas.TensorCat.RibbonDual.Additional
public import Canon.Lemmas.TensorCat.RibbonScalarDim
public import Mathlib.Algebra.Ring.Units
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic.Ring

@[expose] public section
/-! # Twists and traces under functors that preserve the twists -/

namespace TensorCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v v₁ v₂ u u₁ u₂ u₃

section Functor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]

/-- The inverse of a braided monoidal equivalence that preserves the twists preserves the
twists, for the braided structure `TensorCat.inverseBraided` on the inverse functor. -/
theorem PreservesTwist.inverse (e : C ≌ D) [e.functor.Braided] {θ : 𝟭 C ≅ 𝟭 C}
    {θ' : 𝟭 D ≅ 𝟭 D} (h : PreservesTwist e.functor θ θ') :
    @PreservesTwist D _ _ _ C _ _ _ e.inverse (inverseBraided e) θ' θ := by
  intro Y
  apply e.functor.map_injective
  have h1 := e.counit.naturality (θ'.hom.app Y)
  have h2 := θ'.hom.naturality (e.counit.app Y)
  dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at h1 h2
  rw [h (e.inverse.obj Y), ← cancel_mono (e.counit.app Y), h1, h2]

/-- A braided monoidal equivalence carries every automorphism of the identity functor of its
source to an automorphism of the identity functor of its target. -/
theorem exists_preservesTwist_of_isEquivalence (F : C ⥤ D) [F.Braided] [F.IsEquivalence]
    (θ : 𝟭 C ≅ 𝟭 C) : ∃ θ' : 𝟭 D ≅ 𝟭 D, PreservesTwist F θ θ' := by
  let e := F.asEquivalence
  refine ⟨NatIso.ofComponents (fun Y => (e.counitIso.app Y).symm ≪≫
    e.functor.mapIso (θ.app (e.inverse.obj Y)) ≪≫ e.counitIso.app Y) ?_, fun X => ?_⟩
  · intro Y Y' g
    have h3 := θ.hom.naturality (e.inverse.map g)
    simp only [Functor.id_obj, Functor.id_map] at h3
    simp only [Functor.id_obj, Functor.id_map, Iso.trans_hom, Iso.symm_hom, Iso.app_inv,
      Iso.app_hom, Functor.mapIso_hom, Category.assoc, Functor.comp_obj]
    rw [← e.counit_naturality g, ← e.functor.map_comp_assoc, ← h3, e.functor.map_comp_assoc,
      ← e.counitInv_naturality_assoc g]
  · have h3 := θ.hom.naturality (e.unit.app X)
    simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj] at h3
    change e.functor.map (θ.hom.app X) = e.counitInv.app (e.functor.obj X) ≫
      e.functor.map (θ.hom.app (e.inverse.obj (e.functor.obj X))) ≫
        e.counit.app (e.functor.obj X)
    rw [e.counitInv_app_functor, e.counit_app_functor, ← e.functor.map_comp,
      ← e.functor.map_comp, reassoc_of% h3]
    simp

end Functor

section Comp

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
  {E : Type u₃} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]

/-- The composite of two braided monoidal functors that preserve the twists preserves the
twists. -/
theorem PreservesTwist.comp {F : C ⥤ D} [F.Braided] {G : D ⥤ E} [G.Braided]
    {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} {θ'' : 𝟭 E ≅ 𝟭 E} (hF : PreservesTwist F θ θ')
    (hG : PreservesTwist G θ' θ'') : PreservesTwist (F ⋙ G) θ θ'' := by
  intro X
  dsimp only [Functor.comp_obj, Functor.comp_map]
  rw [hF X, hG (F.obj X)]

end Comp

section Twist

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  (F : C ⥤ D) [F.Braided] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}

/-- A braided monoidal functor carries the double braiding of `X` and `Y` to the double
braiding of `F X` and `F Y`, up to the tensorator of `F`. -/
theorem map_braiding_comp_braiding (X Y : C) :
    F.map ((β_ X Y).hom ≫ (β_ Y X).hom) =
      δ F X Y ≫ ((β_ (F.obj X) (F.obj Y)).hom ≫ (β_ (F.obj Y) (F.obj X)).hom) ≫ μ F X Y := by
  simp only [Category.assoc, Functor.map_comp]
  rw [← Functor.LaxBraided.braided, ← Functor.LaxBraided.braided_assoc,
    Functor.Monoidal.δ_μ_assoc]

/-- For a functor that preserves the twists, the twist of `F X ⊗ F Y` is the image of the
twist of `X ⊗ Y`, up to the tensorator of `F`. -/
theorem PreservesTwist.app_tensor (h : PreservesTwist F θ θ') (X Y : C) :
    θ'.hom.app (F.obj X ⊗ F.obj Y) = μ F X Y ≫ F.map (θ.hom.app (X ⊗ Y)) ≫ δ F X Y := by
  rw [h (X ⊗ Y)]
  have hn := θ'.hom.naturality (μ F X Y)
  dsimp only [Functor.id_obj, Functor.id_map] at hn
  rw [reassoc_of% hn, Functor.Monoidal.μ_δ, Category.comp_id]

/-- A faithful braided monoidal functor that preserves the twists reflects the balancing
axiom: if `θ'` is a twist, so is `θ`. -/
theorem IsTwist.of_preservesTwist [F.Faithful] (h : PreservesTwist F θ θ')
    (hθ' : IsTwist θ') : IsTwist θ := by
  intro X Y
  apply F.map_injective
  have h1 := h.app_tensor F X Y
  rw [hθ' (F.obj X) (F.obj Y), ← h X, ← h Y] at h1
  have h2 : F.map (θ.hom.app (X ⊗ Y)) = δ F X Y ≫ (μ F X Y ≫ F.map (θ.hom.app (X ⊗ Y)) ≫
      δ F X Y) ≫ μ F X Y := by simp
  rw [h2, ← h1, ← Category.assoc (β_ X Y).hom, F.map_comp, map_braiding_comp_braiding]
  simp

/-- An essentially surjective braided monoidal functor that preserves the twists carries
the balancing axiom over: if `θ` is a twist, so is `θ'`. -/
theorem IsTwist.map_of_essSurj [F.EssSurj] (h : PreservesTwist F θ θ') (hθ : IsTwist θ) :
    IsTwist θ' := by
  have key : ∀ X Y : C, θ'.hom.app (F.obj X ⊗ F.obj Y) =
      (β_ (F.obj X) (F.obj Y)).hom ≫ (β_ (F.obj Y) (F.obj X)).hom ≫
        (θ'.hom.app (F.obj X) ⊗ₘ θ'.hom.app (F.obj Y)) := by
    intro X Y
    rw [h.app_tensor F X Y, hθ X Y, ← Category.assoc (β_ X Y).hom, F.map_comp,
      map_braiding_comp_braiding, ← h X, ← h Y]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
    rw [← Functor.LaxMonoidal.μ_natural_assoc]
    dsimp only [Functor.id_obj]
    rw [Functor.Monoidal.μ_δ, Category.comp_id]
  intro X' Y'
  let eX : F.obj (F.objPreimage X') ≅ X' := F.objObjPreimageIso X'
  let eY : F.obj (F.objPreimage Y') ≅ Y' := F.objObjPreimageIso Y'
  have hn := θ'.hom.naturality (eX.hom ⊗ₘ eY.hom)
  have hX := θ'.hom.naturality eX.hom
  have hY := θ'.hom.naturality eY.hom
  dsimp only [Functor.id_obj, Functor.id_map] at hn hX hY
  rw [← cancel_epi (eX.hom ⊗ₘ eY.hom), hn, key]
  simp only [Category.assoc]
  rw [tensorHom_comp_tensorHom, ← hX, ← hY, ← tensorHom_comp_tensorHom]
  simp

end Twist

section Ribbon

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  [RightRigidCategory D]
  (F : C ⥤ D) [F.Braided] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}

omit [BraidedCategory C] in
/-- The compatibility of `θ` with the dual of `X` may be checked against the evaluation of
any right dual `X'` of `X`: if `θ_{X'} ⊗ id` and `id ⊗ θ_X` agree after the evaluation
`X' ⊗ X ⟶ 𝟙`, the dual morphism of `θ_X` is the component of `θ` at the chosen dual of
`X`. -/
theorem rightAdjointMate_app_of_exactPairing (θ : 𝟭 C ≅ 𝟭 C) (X X' : C) [ExactPairing X X']
    (h : θ.hom.app X' ▷ X ≫ ε_ X X' = X' ◁ θ.hom.app X ≫ ε_ X X') :
    rightAdjointMate (θ.hom.app X) = θ.hom.app (Xᘁ : C) := by
  have h1 : Pivotal.rightMate X X' X X' (θ.hom.app X) = θ.hom.app X' := by
    apply Pivotal.eq_of_whiskerRight_comp_evaluation_eq (X := X) (X' := X')
    rw [Pivotal.rightMate_evaluation, h]
  exact Pivotal.rightMate_eq_of_comm X X' (Xᘁ : C) (θ.hom.app X) (θ.hom.app X')
    (θ.hom.app (Xᘁ : C)) h1 (θ.hom.naturality _).symm

/-- A faithful braided monoidal functor that preserves the twists reflects ribbon
structures: if `θ'` is a ribbon structure, so is `θ`. -/
theorem IsRibbon.of_preservesTwist [F.Faithful] (h : PreservesTwist F θ θ')
    (hθ' : IsRibbon θ') : IsRibbon θ := by
  refine ⟨IsTwist.of_preservesTwist F h hθ'.1, fun X =>
    rightAdjointMate_app_of_exactPairing θ X (Xᘁ : C) ?_⟩
  let : ExactPairing (F.obj X) (F.obj (Xᘁ : C)) := Functor.Monoidal.mapExactPairing F X (Xᘁ : C)
  have h1 := hθ'.whiskerRight_app_comp_evaluation (F.obj X) (F.obj (Xᘁ : C))
  change θ'.hom.app (F.obj (Xᘁ : C)) ▷ F.obj X ≫ (μ F (Xᘁ : C) X ≫ F.map (ε_ X (Xᘁ : C)) ≫ η F) =
    F.obj (Xᘁ : C) ◁ θ'.hom.app (F.obj X) ≫ (μ F (Xᘁ : C) X ≫ F.map (ε_ X (Xᘁ : C)) ≫ η F) at h1
  rw [← h X, ← h (Xᘁ : C)] at h1
  dsimp only [Functor.id_obj] at h1
  rw [μ_natural_left_assoc, μ_natural_right_assoc, cancel_epi,
    ← Category.assoc, ← Category.assoc, cancel_mono, ← F.map_comp, ← F.map_comp] at h1
  exact F.map_injective h1

/-- An essentially surjective braided monoidal functor that preserves the twists carries
ribbon structures over: if `θ` is a ribbon structure, so is `θ'`. -/
theorem IsRibbon.map_of_essSurj [F.EssSurj] (h : PreservesTwist F θ θ') (hθ : IsRibbon θ) :
    IsRibbon θ' := by
  refine ⟨IsTwist.map_of_essSurj F h hθ.1, fun Y => ?_⟩
  let X : C := F.objPreimage Y
  let e : F.obj X ≅ Y := F.objObjPreimageIso Y
  let p : ExactPairing (F.obj X) (F.obj (Xᘁ : C)) :=
    Functor.Monoidal.mapExactPairing F X (Xᘁ : C)
  let q : ExactPairing Y (F.obj (Xᘁ : C)) := exactPairingCongrLeft e.symm
  apply rightAdjointMate_app_of_exactPairing θ' Y (F.obj (Xᘁ : C))
  change θ'.hom.app (F.obj (Xᘁ : C)) ▷ Y ≫ (F.obj (Xᘁ : C) ◁ e.inv ≫
      (μ F (Xᘁ : C) X ≫ F.map (ε_ X (Xᘁ : C)) ≫ η F)) =
    F.obj (Xᘁ : C) ◁ θ'.hom.app Y ≫ (F.obj (Xᘁ : C) ◁ e.inv ≫
      (μ F (Xᘁ : C) X ≫ F.map (ε_ X (Xᘁ : C)) ≫ η F))
  have hn := θ'.hom.naturality e.inv
  dsimp only [Functor.id_obj, Functor.id_map] at hn
  have h1 := hθ.whiskerRight_app_comp_evaluation X (Xᘁ : C)
  rw [← whiskerLeft_comp_assoc, ← hn, whiskerLeft_comp_assoc, ← h X, ← h (Xᘁ : C)]
  dsimp only [Functor.id_obj]
  rw [← whisker_exchange_assoc, μ_natural_left_assoc, μ_natural_right_assoc,
    ← F.map_comp_assoc, h1, F.map_comp_assoc]

/-- Under a braided monoidal equivalence that preserves the twists, `θ` is a ribbon
structure if and only if `θ'` is. -/
theorem isRibbon_iff_of_preservesTwist [F.IsEquivalence] (h : PreservesTwist F θ θ') :
    IsRibbon θ ↔ IsRibbon θ' :=
  ⟨IsRibbon.map_of_essSurj F h, IsRibbon.of_preservesTwist F h⟩

/-- A braided monoidal functor that preserves the twists preserves traces: the trace of
`F f` is the image of the trace of `f`, transported along the unit isomorphism of `F`. -/
theorem ribbonTrace_map (h : PreservesTwist F θ θ') {X : C} (f : X ⟶ X) :
    ribbonTrace θ' (F.map f) = ε F ≫ F.map (ribbonTrace θ f) ≫ η F := by
  let : ExactPairing (F.obj X) (F.obj (Xᘁ : C)) := Functor.Monoidal.mapExactPairing F X (Xᘁ : C)
  rw [ribbonTrace_eq_of_exactPairing θ' (F.obj X) (F.obj (Xᘁ : C)) (F.map f),
    ribbonTrace_eq_of_exactPairing θ X (Xᘁ : C) f]
  change (ε F ≫ F.map (η_ X (Xᘁ : C)) ≫ δ F X (Xᘁ : C)) ≫
      (F.map f ≫ θ'.hom.app (F.obj X)) ▷ F.obj (Xᘁ : C) ≫
      (β_ (F.obj X) (F.obj (Xᘁ : C))).hom ≫ (μ F (Xᘁ : C) X ≫ F.map (ε_ X (Xᘁ : C)) ≫ η F) = _
  rw [← h X, ← F.map_comp]
  simp only [Category.assoc]
  rw [Functor.OplaxMonoidal.δ_natural_left_assoc, ← Functor.LaxBraided.braided_assoc]
  dsimp only [Functor.id_obj]
  rw [Functor.Monoidal.δ_μ_assoc]
  simp only [Functor.map_comp, Category.assoc]

/-- A braided monoidal functor that preserves the twists preserves dimensions: the dimension
of `F X` is the image of the dimension of `X`, transported along the unit isomorphism of
`F`. -/
theorem ribbonDim_map (h : PreservesTwist F θ θ') (X : C) :
    ribbonDim θ' (F.obj X) = ε F ≫ F.map (ribbonDim θ X) ≫ η F := by
  unfold ribbonDim
  rw [← ribbonTrace_map F h, F.map_id]

/-- A braided monoidal functor that preserves the twists preserves the traces of the double
braidings: `s_{F X, F Y}` is the image of `s_{X, Y}`, transported along the unit isomorphism
of `F`. -/
theorem sPairing_map (h : PreservesTwist F θ θ') (X Y : C) :
    sPairing θ' (F.obj X) (F.obj Y) = ε F ≫ F.map (sPairing θ X Y) ≫ η F := by
  have hc := ribbonTrace_conj θ' (Functor.Monoidal.μIso F X Y)
    ((β_ (F.obj X) (F.obj Y)).hom ≫ (β_ (F.obj Y) (F.obj X)).hom)
  rw [Functor.Monoidal.μIso_inv, Functor.Monoidal.μIso_hom,
    ← map_braiding_comp_braiding F X Y, ribbonTrace_map F h] at hc
  exact hc.symm

end Ribbon

section Scalar

variable (k : Type w) [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]

/-- A faithful linear functor preserves the scalar of an endomorphism. -/
theorem endScalar_map (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Faithful] {X : C} (f : X ⟶ X) :
    endScalar k (F.map f) = endScalar k f := by
  have h : ∀ a : k, a • 𝟙 (F.obj X) = F.map f ↔ a • 𝟙 X = f := by
    intro a
    rw [← F.map_id, ← F.map_smul]
    exact ⟨fun h => F.map_injective h, fun h => congrArg F.map h⟩
  have hiff : (∃! a : k, a • 𝟙 (F.obj X) = F.map f) ↔ ∃! a : k, a • 𝟙 X = f :=
    existsUnique_congr h
  unfold endScalar
  by_cases h1 : ∃! a : k, a • 𝟙 X = f
  · rw [dite_eq_left h1, dite_eq_left (hiff.2 h1)]
    exact h1.unique ((h _).1 (hiff.2 h1).choose_spec.1) h1.choose_spec.1
  · rw [dite_eq_right h1, dite_eq_right (fun h2 => h1 (hiff.1 h2))]

variable [MonoidalCategory C] [MonoidalCategory D]

/-- A faithful linear monoidal functor preserves the scalar of an endomorphism of the unit
object, transported along the unit isomorphism of the functor. -/
theorem endScalar_unit_map (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] [F.Faithful]
    (f : 𝟙_ C ⟶ 𝟙_ C) : endScalar k (ε F ≫ F.map f ≫ η F) = endScalar k f := by
  rw [← endScalar_map k F f]
  exact endScalar_eq_of_iso k (Functor.Monoidal.εIso F) (by simp)

variable [BraidedCategory C] [BraidedCategory D]
  (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k] [F.Faithful]
  {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}

/-- A faithful linear braided monoidal functor that preserves the twists preserves the
scalars of the twists: `θ'_{F X} = θ_X` in `k`. -/
theorem twistScalar_map [RightRigidCategory C] [RightRigidCategory D]
    (h : PreservesTwist F θ θ') (X : C) :
    twistScalar k θ' (F.obj X) = twistScalar k θ X := by
  unfold twistScalar
  rw [← h X, endScalar_map]

variable [RightRigidCategory C] [RightRigidCategory D]

/-- A faithful linear braided monoidal functor that preserves the twists preserves
dimensions: `dim (F X) = dim X` in `k`. -/
theorem ribbonScalarDim_map (h : PreservesTwist F θ θ') (X : C) :
    ribbonScalarDim k θ' (F.obj X) = ribbonScalarDim k θ X := by
  unfold ribbonScalarDim
  rw [ribbonDim_map F h, endScalar_unit_map]

/-- A faithful linear braided monoidal functor that preserves the twists preserves the
traces of the double braidings: `s_{F X, F Y} = s_{X, Y}` in `k`. -/
theorem endScalar_sPairing_map (h : PreservesTwist F θ θ') (X Y : C) :
    endScalar k (sPairing θ' (F.obj X) (F.obj Y)) = endScalar k (sPairing θ X Y) := by
  rw [sPairing_map F h, endScalar_unit_map]

end Scalar

end TensorCat
