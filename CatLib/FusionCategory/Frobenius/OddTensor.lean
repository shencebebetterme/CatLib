/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:07:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OddProduct
public import CatLib.FusionCategory.Dimension.BlockUnitAction

/-! # The odd trace in the crossed product corner

To compute the intrinsic identity of (9.4), use the self-dual object
`Y = (X ⊠ Z, σ)` with `Z = Xᘁ`. The square of `Y` has neutral coefficient
`(X ⊗ Z, Z ⊗ X)`. The two pairings `X ⊣ Z` and `Z ⊣ X` give a cup and a cap
on `Y`. The twisted tensor comparisons transport both triangle identities.
The resulting closure is the product of the two endpoint traces in the
linking multifusion category. Its square is the intrinsic squared norm of `Y`.

Constructing the corner with these tensor comparisons remains an input.
Neither duality maps in the corner nor numerical trace identities are assumed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter BlockMorita Limits
open scoped Classical CategoryTheory.Prod
attribute [local instance] Abelian.hasFiniteBiproducts preservesBinaryBiproducts_of_preservesBinaryCoproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {k : Type*} [Field k] {A B : Type*} [Category* A] [Category* B]
  [MultifusionCategory k A] [FusionCategory k B]
  {U V : A} {u : Retract U (𝟙_ A)} {v : Retract V (𝟙_ A)}

/-- Local multiplication data for the odd object represented by `(X,Z)`.
In the crossed product construction `E` and `T` take pairs to the even
and odd parts of the corner at `U ⊠ V`, respectively. The unit projector
acts as the identity after applying `E`. Multiplication on the right of
an odd object transposes the two even factors. Only the two unitors and
the associator on three copies of this odd object are required. -/
structure OddTensor (k : Type*) [Field k]
    {A B : Type*} [Category* A] [Category* B]
    [MultifusionCategory k A] [FusionCategory k B]
    {U V : A} (u : Retract U (𝟙_ A)) (v : Retract V (𝟙_ A)) (X Z : A) (Y : B) where
  E : RightExactBilinearFunctor k A A B
  T : A × A ⥤ B
  support : E.obj.map ((u.r ≫ u.i) ×ₘ (v.r ≫ v.i)) = 𝟙 _
  unit : 𝟙_ B ≅ E.obj.obj (𝟙_ A, 𝟙_ A)
  label : Y ≅ T.obj (X,Z)
  square : Y ⊗ Y ≅ E.obj.obj (X ⊗ Z, Z ⊗ X)
  left (P Q : A) : E.obj.obj (P,Q) ⊗ Y ≅ T.obj (P ⊗ X, Q ⊗ Z)
  right (P Q : A) : Y ⊗ E.obj.obj (P,Q) ≅ T.obj (X ⊗ Q, Z ⊗ P)
  left_nat {P Q R S : A} (f : P ⟶ R) (g : Q ⟶ S) :
    E.obj.map (f ×ₘ g) ▷ Y ≫ (left R S).hom =
      (left P Q).hom ≫ T.map ((f ▷ X) ×ₘ (g ▷ Z))
  right_nat {P Q R S : A} (f : P ⟶ R) (g : Q ⟶ S) :
    Y ◁ E.obj.map (f ×ₘ g) ≫ (right R S).hom =
      (right P Q).hom ≫ T.map ((X ◁ g) ×ₘ (Z ◁ f))
  left_unit :
    unit.hom ▷ Y ≫ (left _ _).hom ≫ T.map ((λ_ X).hom ×ₘ (λ_ Z).hom) =
      (λ_ Y).hom ≫ label.hom
  right_unit :
    Y ◁ unit.hom ≫ (right _ _).hom ≫ T.map ((ρ_ X).hom ×ₘ (ρ_ Z).hom) =
      (ρ_ Y).hom ≫ label.hom
  assoc :
    square.hom ▷ Y ≫ (left _ _).hom ≫ T.map ((α_ X Z X).hom ×ₘ (α_ Z X Z).hom) =
      (α_ Y Y Y).hom ≫ Y ◁ square.hom ≫ (right _ _).hom

namespace OddTensor
variable {X Z : A} {Y : B} (P : OddTensor k u v X Z Y)
  (a : ExactPairing X Z) (b : ExactPairing Z X)

/-- The two cups give a cup in the corner. -/
def cup : 𝟙_ B ⟶ Y ⊗ Y :=
  P.unit.hom ≫ P.E.obj.map (a.coevaluation' ×ₘ b.coevaluation') ≫ P.square.inv

/-- The caps occur in reverse order since the second odd label is transposed. -/
def cap : Y ⊗ Y ⟶ 𝟙_ B :=
  P.square.hom ≫ P.E.obj.map (b.evaluation' ×ₘ a.evaluation') ≫ P.unit.inv

private abbrev leftUnit := P.unit.hom ▷ Y ≫ (P.left _ _).hom
private abbrev rightUnit := Y ◁ P.unit.hom ≫ (P.right _ _).hom
private abbrev leftSquare := P.square.hom ▷ Y ≫ (P.left _ _).hom
private abbrev rightSquare := Y ◁ P.square.hom ≫ (P.right _ _).hom

private theorem cup_left :
    P.cup a b ▷ Y ≫ P.leftSquare =
      P.leftUnit ≫ P.T.map ((a.coevaluation' ▷ X) ×ₘ (b.coevaluation' ▷ Z)) := by
  simp [cup, leftUnit, leftSquare, comp_whiskerRight, P.left_nat]

private theorem cup_right :
    Y ◁ P.cup a b ≫ P.rightSquare =
      P.rightUnit ≫ P.T.map ((X ◁ b.coevaluation') ×ₘ (Z ◁ a.coevaluation')) := by
  simp [cup, rightUnit, rightSquare, whiskerLeft_comp, P.right_nat]

private theorem cap_left :
    P.cap a b ▷ Y ≫ P.leftUnit =
      P.leftSquare ≫ P.T.map ((b.evaluation' ▷ X) ×ₘ (a.evaluation' ▷ Z)) := by
  simp [cap, leftUnit, leftSquare, comp_whiskerRight, P.left_nat]

private theorem cap_right :
    Y ◁ P.cap a b ≫ P.rightUnit =
      P.rightSquare ≫ P.T.map ((X ◁ a.evaluation') ×ₘ (Z ◁ b.evaluation')) := by
  simp [cap, rightUnit, rightSquare, whiskerLeft_comp, P.right_nat]

private theorem assoc_hom :
    (α_ Y Y Y).hom ≫ P.rightSquare =
      P.leftSquare ≫ P.T.map ((α_ X Z X).hom ×ₘ (α_ Z X Z).hom) := by
  rw [leftSquare, Category.assoc, P.assoc]

private theorem assoc_inv :
    (α_ Y Y Y).inv ≫ P.leftSquare =
      P.rightSquare ≫ P.T.map ((α_ X Z X).inv ×ₘ (α_ Z X Z).inv) := by
  apply (cancel_epi (α_ Y Y Y).hom).mp
  rw [Iso.hom_inv_id_assoc, ← Category.assoc (α_ Y Y Y).hom, P.assoc_hom,
    Category.assoc, ← P.T.map_comp]
  simp only [prod_comp, Iso.hom_inv_id]
  rw [← prod_id, P.T.map_id, Category.comp_id]

private theorem unit_left :
    P.leftUnit ≫ P.T.map ((λ_ X).hom ×ₘ (λ_ Z).hom) = (λ_ Y).hom ≫ P.label.hom := by
  rw [leftUnit, Category.assoc, P.left_unit]

private theorem unit_right :
    P.rightUnit ≫ P.T.map ((ρ_ X).hom ×ₘ (ρ_ Z).hom) = (ρ_ Y).hom ≫ P.label.hom := by
  rw [rightUnit, Category.assoc, P.right_unit]

/-- The first triangle reduces to the two original triangles in `A`. -/
theorem snake_left :
    P.cup a b ▷ Y ≫ (α_ Y Y Y).hom ≫ Y ◁ P.cap a b = (λ_ Y).hom ≫ (ρ_ Y).inv := by
  apply (cancel_mono P.rightUnit).mp
  rw [Category.assoc, Category.assoc, P.cap_right, ← Category.assoc (α_ Y Y Y).hom, P.assoc_hom,
    Category.assoc, ← Category.assoc (_ ▷ Y), P.cup_left, Category.assoc,
    ← P.T.map_comp, ← P.T.map_comp]
  simp only [prod_comp, a.evaluation_coevaluation', b.evaluation_coevaluation']
  apply (cancel_mono (P.T.mapIso ((ρ_ X).prod (ρ_ Z))).hom).mp
  change _ ≫ P.T.map ((ρ_ X).hom ×ₘ (ρ_ Z).hom) = _ ≫ P.T.map ((ρ_ X).hom ×ₘ (ρ_ Z).hom)
  rw [Category.assoc, ← P.T.map_comp, Category.assoc ((λ_ Y).hom ≫ (ρ_ Y).inv),
    P.unit_right, Category.assoc (λ_ Y).hom, Iso.inv_hom_id_assoc]
  simp only [prod_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact P.left_unit

/-- The second triangle uses the inverse associator. -/
theorem snake_right :
    Y ◁ P.cup a b ≫ (α_ Y Y Y).inv ≫ P.cap a b ▷ Y = (ρ_ Y).hom ≫ (λ_ Y).inv := by
  apply (cancel_mono P.leftUnit).mp
  rw [Category.assoc, Category.assoc, P.cap_left, ← Category.assoc (α_ Y Y Y).inv, P.assoc_inv,
    Category.assoc, ← Category.assoc (Y ◁ _), P.cup_right, Category.assoc,
    ← P.T.map_comp, ← P.T.map_comp]
  simp only [prod_comp, a.coevaluation_evaluation', b.coevaluation_evaluation']
  apply (cancel_mono (P.T.mapIso ((λ_ X).prod (λ_ Z))).hom).mp
  change _ ≫ P.T.map ((λ_ X).hom ×ₘ (λ_ Z).hom) = _ ≫ P.T.map ((λ_ X).hom ×ₘ (λ_ Z).hom)
  rw [Category.assoc, ← P.T.map_comp, Category.assoc ((ρ_ Y).hom ≫ (λ_ Y).inv),
    P.unit_left, Category.assoc (ρ_ Y).hom, Iso.inv_hom_id_assoc]
  simp only [prod_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact P.right_unit

/-- The induced self-duality of the odd object. -/
@[instance_reducible] def pairing : ExactPairing Y Y where
  coevaluation' := P.cup a b
  evaluation' := P.cap a b
  coevaluation_evaluation' := P.snake_right a b
  evaluation_coevaluation' := P.snake_left a b

private theorem scalar_pair (r s : k) :
    P.E.obj.map ((r • 𝟙 U) ×ₘ (s • 𝟙 V)) = (r * s) • 𝟙 _ := by
  let L := Prod.sectL A V ⋙ P.E.obj
  let R := Prod.sectR U A ⋙ P.E.obj
  let : PreservesFiniteColimits L := (P.E.property.1 V).1
  let : PreservesFiniteColimits R := (P.E.property.2 U).1
  let : L.Additive := Functor.additive_of_preservesBinaryBiproducts _
  let : R.Additive := Functor.additive_of_preservesBinaryBiproducts _
  let : L.Linear k := (P.E.property.1 V).2
  let : R.Linear k := (P.E.property.2 U).2
  have eq : P.E.obj.map ((r • 𝟙 U) ×ₘ (s • 𝟙 V)) =
      L.map (r • 𝟙 U) ≫ R.map (s • 𝟙 V) := by
    change _ = P.E.obj.map ((r • 𝟙 U) ×ₘ 𝟙 V) ≫ P.E.obj.map (𝟙 U ×ₘ (s • 𝟙 V))
    simp [← Functor.map_comp]
  rw [eq, L.map_smul, R.map_smul, L.map_id, R.map_id, Linear.smul_comp,
    Category.id_comp, smul_smul]
  rfl

variable [IsAlgClosed k] [Simple U] [Simple V]

/-- Bilinearity and the support projection evaluate any pair of unit
endomorphisms at the two chosen simple unit summands. -/
theorem map_unit (f g : 𝟙_ A ⟶ 𝟙_ A) :
    P.E.obj.map (f ×ₘ g) =
      (unitComponent k u (End.of f) * unitComponent k v (End.of g)) • 𝟙 _ := by
  let i := P.E.obj.map (u.i ×ₘ v.i)
  let r := P.E.obj.map (u.r ×ₘ v.r)
  have e : r ≫ i = 𝟙 _ := by
    rw [show r ≫ i = _ from (P.E.obj.map_comp _ _).symm]
    exact P.support
  have sc : i ≫ P.E.obj.map (f ×ₘ g) ≫ r =
      (unitComponent k u (End.of f) * unitComponent k v (End.of g)) • 𝟙 _ := by
    rw [← P.scalar_pair, unitComponent_spec, unitComponent_spec]
    dsimp only [i, r]
    rw [← P.E.obj.map_comp, ← P.E.obj.map_comp]
    rfl
  calc
    _ = (r ≫ i) ≫ P.E.obj.map (f ×ₘ g) ≫ (r ≫ i) := by rw [e, Category.id_comp, Category.comp_id]
    _ = r ≫ (i ≫ P.E.obj.map (f ×ₘ g) ≫ r) ≫ i := by simp only [Category.assoc]
    _ = _ := by rw [sc, Linear.smul_comp, Category.id_comp, Linear.comp_smul, e]

/-- One closure in the corner contains both endpoint traces of the coefficient. -/
theorem pairing_trace :
    pairingTrace k (P.pairing a b) (P.pairing a b) = blockPairingNorm k u v a b := by
  rw [pairingTrace_eq_iff]
  change P.cup a b ≫ P.cap a b = _
  simp only [cup, cap, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (P.E.obj.map _), ← P.E.obj.map_comp, prod_comp,
    P.map_unit, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.hom_inv_id]
  rfl

include P in
/-- When `Y` is simple, the square of the closure computes its intrinsic
squared norm for every comparison with the double dual. -/
theorem squared_norm [Simple Y] (s : Y ≅ (doubleDual B).obj Y) :
    squaredNormOfIso k s = blockPairingNorm k u v a b ^ 2 := by
  rw [← pairingNorm_eq k (P.pairing a b) (P.pairing a b) s, pairingNorm,
    P.pairing_trace, pow_two]

end OddTensor

namespace ModuleLink

open DeligneTensorProduct
attribute [local instance] fusionProductCategory FusionGrading.neutralFusionCategory
universe w

variable {C D B : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} B]
  [FusionCategory ℂ C] [FusionCategory ℂ D] [FusionCategory ℂ B] [Fintype (SimpleClass B)]
  {M A : Type*} [Category* M] [Category* A] [Abelian M] [Linear ℂ M] [MonoidalLeftAction C M]
  [MultifusionCategory ℂ A] {U V : A} [Simple U] [Simple V]
  {u : Retract U (𝟙_ A)} {v : Retract V (𝟙_ A)}
  (L : ModuleLink C M u v) {γ : FusionGrading ℂ B ℤˣ}

omit [Fintype (SimpleClass B)] in
/-- The intrinsic identity in (9.4) from the twisted tensor comparisons. -/
theorem squaredNorm_of_oddTensor (J : M) (Y : B) [Simple Y]
    (T : OddTensor ℂ u v (L.image J) ((L.image J)ᘁ : A) Y)
    (s : Y ≅ (doubleDual B).obj Y) :
    squaredNormOfIso ℂ s = L.squaredNorm J ^ 2 := by
  let a := (semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) (L.image J)).some
  exact T.squared_norm (HasRightDual.exact (X := L.image J)) (reversePairing a) s

variable (morita : AreCategoricallyMoritaEquivalent.{w,0} ℂ C D)
  (e : γ.Component 1 ≌ FusionProduct ℂ C D) [e.functor.Monoidal] [e.functor.Linear ℂ]

include morita e in
/-- For the intrinsic quotient alone, one odd realization of each diagonal
coefficient suffices. The full labeling of the odd component is unnecessary. -/
theorem divides_of_oddTensor
    (odd : ∀ (J : M) [Simple J], ∃ (Y : B) (_ : Simple Y), γ.degree (SimpleClass.of Y) = -1 ∧
      Nonempty (OddTensor ℂ u v (L.image J) ((L.image J)ᘁ : A) Y))
    (h : ∀ (E : Type 1) [Category.{0} E] [FusionCategory ℂ E], Divisibility E) :
    L.Divides := by
  intro s J _
  obtain ⟨Y, _, deg, ⟨T⟩⟩ := odd J
  let := SimpleClass.fintype ℂ C
  let := SimpleClass.fintype ℂ D
  let := SimpleClass.fintype ℂ (FusionProduct ℂ C D)
  let := SimpleClass.fintype ℂ (γ.Component 1)
  let r := simpleDoubleDualIso (C := D) ℂ
  let t := simpleDoubleDualIso (C := γ.Component 1) ℂ
  let z := simpleDoubleDualIso (C := FusionProduct ℂ C D) ℂ
  let b := (semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) Y).some
  have hi := graded_divisibility h γ (faithful_of_odd γ Y deg) t Y b
  have eq : categoricalDimOfIso ℂ t = categoricalDimOfIso ℂ s ^ 2 := by
    rw [categoricalDimOfIso_equivalence ℂ t z e, categoricalDim_deligne ℂ s r z,
      ← morita.categoricalDim s r, pow_two]
  rw [eq, L.squaredNorm_of_oddTensor J Y T b, ← div_pow] at hi
  exact IsIntegral.of_pow (by decide : 0 < 2) hi

variable [Fintype (SimpleClass M)] [Nonempty (SimpleClass M)]
  (P : OddProduct C M γ)
  (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
  (ss : ∀ Y : M, IsFiniteSemisimple Y)
  (tensor : ∀ (J : M) [Simple J],
    Nonempty (OddTensor ℂ u v (L.image J) ((L.image J)ᘁ : A) ((P.row (SimpleClass.of J)).obj J)))
include morita e irr ss tensor

/-- The two identities (9.4) follow from a structural odd product with the
twisted tensor comparisons, for any normalized module FP vector. -/
theorem hasGradedCorner_of_oddTensor (d : M → ℝ) (hd : IsModuleFPDimension (C := C) ℂ d)
    (hN : (∑ i : SimpleClass M, d i.rep ^ 2) = fusionGlobalFPDim (C := C) ℂ) :
    L.HasGradedCorner d := by
  apply L.hasGradedCorner_of_oddProduct P morita e irr ss _ d hd hN
  intro J _
  let i := SimpleClass.of J
  let Y := (P.row i).obj J
  let : Simple Y := Simple.of_iso
    ((P.row i).mapIso (SimpleClass.repOfIso J).symm ≪≫ P.realize i i)
  let b := (semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) Y).some
  exact ⟨b, L.squaredNorm_of_oddTensor J Y (tensor J).some b⟩

/-- Theorem 1.2 conditional on Theorem 1.1 and the categorical construction
in §9.3, with both numerical identities proved inside the reduction. -/
theorem module_divisibility_of_oddTensor [FiniteAbelianCategory ℂ M] [LinearModuleCategory C M ℂ]
    (h : ∀ (E : Type 1) [Category.{0} E] [FusionCategory ℂ E], Divisibility E) :
    L.Divides ∧ (IsPseudoUnitary C → ∀ d : M → ℝ, IsModuleFPDimension (C := C) ℂ d →
      (∑ i : SimpleClass M, d i.rep ^ 2) = fusionGlobalFPDim (C := C) ℂ →
      ∀ (J : M) [Simple J], IsIntegral ℤ (fusionGlobalFPDim (C := C) ℂ / d J)) :=
  L.module_divisibility h irr ss (L.hasGradedCorner_of_oddTensor morita e P irr ss tensor)

end ModuleLink

end CatLib.Frobenius
