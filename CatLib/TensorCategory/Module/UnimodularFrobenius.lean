/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:52:08 +08:00
-/
module

public import CatLib.TensorCategory.Module.UnimodularInternalHom
public import CatLib.TensorCategory.Module.DeligneUnimodular
public import CatLib.TensorCategory.Module.DualLeftModule
public import CatLib.TensorCategory.Module.FrobeniusRegular
public import CatLib.TensorCategory.Module.EnvelopingExactAction

/-! # The canonical Frobenius algebra of a unimodular multitensor category

The dual regular module corresponds to an object `D`. By the two dualities
at the units of the source and the enveloping category, maps to `D` from
projectives are naturally maps to the unit. Restricted Yoneda thus
identifies `D` with the unit, giving (7.66) as a right-module isomorphism.
The coalgebra and the two bimodule equations follow from EGNO 7.20.1.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfBimodule
open CategoryTheory MonoidalCategory MonoidalLeftAction ModuleInternalHom
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

universe u v w l
variable {k : Type l} [Field k] {C : Type u} {E : Type w} [Category.{v} C] [Category.{v} E]
  [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k E] [MonoidalLeftAction E C]
  [LinearModuleCategory E C k] {H : C → E} (h : ∀ V, ModuleInternalHom E (𝟙_ C) V (H V))

section Detect
variable (J : C × C ⥤ E) (e : J ⋙ actionRight E (𝟙_ C) ≅ tensor C)
    (c : Radford.Pairing k (𝟙_ C)) (b : Radford.Pairing k (𝟙_ E))
    {D : C} (a : H D ≅ (H (𝟙_ C))ᘁ)

/-- Apply the enveloping duality to the internal Hom of a projective. -/
def unitFunctional (P : C) [Projective P] : (P ⟶ D) ≃ Module.Dual k (𝟙_ C ⟶ P) :=
  letI := projective_internalHom h P
  (toUnit h J e a P).trans ((b.form (H P)).toEquiv.trans (fromUnit h P).symm.dualMap.toEquiv)

theorem unitFunctional_natural {P Q : C} [Projective P] [Projective Q] (f : P ⟶ Q)
    (g : Q ⟶ D) (x : 𝟙_ C ⟶ P) :
    unitFunctional h J e b a P (f ≫ g) x = unitFunctional h J e b a Q g (x ≫ f) := by
  let _ : Projective ((functor h).obj P) := projective_internalHom h P
  let _ : Projective ((functor h).obj Q) := projective_internalHom h Q
  let _ := projective_internalHom h P
  let _ := projective_internalHom h Q
  change b.form (H P) (toUnit h J e a P (f ≫ g)) ((fromUnit h P).symm x) =
    b.form (H Q) (toUnit h J e a Q g) ((fromUnit h Q).symm (x ≫ f))
  rw [toUnit_natural, b.natural]
  congr 1
  apply (fromUnit h Q).injective
  rw [fromUnit_natural, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

include h e c b a in
/-- The object realizing the dual regular module is the unit. -/
theorem nonempty_iso_unit : Nonempty (D ≅ 𝟙_ C) := by
  let s (P : C) [Projective P] := (unitFunctional h J e b a P).trans (c.form P).symm.toEquiv
  obtain ⟨i, _⟩ := exists_iso_of_projective_yoneda s (fun P Q _ _ f g => by
    apply (c.form P).injective
    ext x
    change c.form P ((c.form P).symm _) x = c.form P (f ≫ (c.form Q).symm _) x
    rw [LinearEquiv.apply_symm_apply, c.natural, LinearEquiv.apply_symm_apply]
    exact unitFunctional_natural h J e b a f g x)
  exact ⟨i⟩
end Detect

variable (T : DeligneTensorProduct.{v,max (v+1) l} k C C E)
  (e : T.tensor.obj ⋙ actionRight E (𝟙_ C) ≅ tensor C)
  (unit : 𝟙_ E ≅ T.tensor.obj.obj (𝟙_ C, 𝟙_ C)) (ex : IsExactModuleAction E C)
  (uC : IsUnimodularMultitensorCategory k C)
local notation "A" => Mon.X (endAlgebra (h (𝟙_ C)))

/-- Equation (7.66) for a possibly decomposable unit. -/
def unimodularRegularIso : RightModules.dualRegular (A) ≅ RightModules.regular (A) := by
  let K := comparisonEquivalence h ex T.tensor.obj e
  let R := RightModules.dualRegular (A)
  let D := K.inverse.obj R
  let d := K.counitIso.app R
  let a : H D ≅ (H (𝟙_ C))ᘁ := (rightModuleMonad (A)).forget.mapIso d
  let i := (nonempty_iso_unit h T.tensor.obj e uC.some (T.isUnimodular unit uC).some a).some
  exact d.symm ≪≫ (comparison h).mapIso i ≪≫ comparisonGeneratorIso h

/-- EGNO 7.20.4 with the comultiplication and counit of (7.67)–(7.68). -/
theorem canonical_isFrobenius :
    letI := FrobeniusPairing.ofRegularIso (A) (unimodularRegularIso h T e unit ex uC)
    IsFrobeniusAlgebraObject (A) :=
  FrobeniusPairing.isFrobenius_ofRegularIso (A) _

/-- In the regular enveloping category, exactness of the action follows
from the exterior multiplication and the linear Deligne property. -/
theorem canonical_isFrobenius_of_product
    (m : T.tensor.obj.prod T.tensor.obj ⋙ tensor E ≅ envelopingProduct C ⋙ T.tensor.obj) :
    letI := FrobeniusPairing.ofRegularIso (A)
      (unimodularRegularIso h T e unit (envelopingExactAction T e m) uC)
    IsFrobeniusAlgebraObject (A) :=
  canonical_isFrobenius h T e unit (envelopingExactAction T e m) uC

/-- The regular orbit adjunction supplies the internal end algebra itself. -/
def envelopingAlgebra
    (m : T.tensor.obj.prod T.tensor.obj ⋙ tensor E ≅ envelopingProduct C ⋙ T.tensor.obj) : Mon E :=
  endAlgebra (internalHom (k := k) (envelopingExactAction T e m) (𝟙_ C))

include unit uC in
/-- Construct the canonical algebra, its coalgebra, and the Frobenius law
directly from the regular action of a monoidal Deligne product. -/
theorem envelopingAlgebra_frobenius
    (m : T.tensor.obj.prod T.tensor.obj ⋙ tensor E ≅ envelopingProduct C ⋙ T.tensor.obj) :
    ∃ c : ComonObj (envelopingAlgebra T e m).X, @IsFrobeniusAlgebraObject E _ _
      (envelopingAlgebra T e m).X _ c := by
  let ex := envelopingExactAction T e m
  let h := internalHom (k := k) ex
  let φ := unimodularRegularIso h T e unit ex uC
  exact ⟨FrobeniusPairing.ofRegularIso _ φ, FrobeniusPairing.isFrobenius_ofRegularIso _ φ⟩

end CatLib.HopfBimodule
