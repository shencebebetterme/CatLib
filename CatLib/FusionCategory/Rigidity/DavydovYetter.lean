/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 02:14:06 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.TensorCobar
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import CatLib.CategoryTheory.Monoidal.RelativeCenterLinear
public import CatLib.CategoryTheory.Semisimple.FiniteFunctorAdjoint
public import CatLib.FusionCategory.Center.Induction
public import CatLib.FusionCategory.Center.Rigid
public import CatLib.TensorCategory.Module.RelativeCenterAdjoint

/-! # Davydov–Yetter cohomology by relative injectives

For a tensor functor `F : C ⥤ D`, use the relative center `Z(F)` and the
forgetful functor `U : Z(F) ⥤ D`. Push the induced central unit `I(𝟙)`
through `F` and call the resulting object `A`. The cobar resolution of `Q`
has terms `Q ⊗ A ⊗ ⋯ ⊗ A`. For right-dualizable `Q`, each term
is injective relative to `U`. The counit contracts the resolution after
applying `U`. Consequently
`Hom_{Z(F)}(P,−)` on this resolution computes relative Ext.

This is the relative Ext model of Faitg, Gainutdinov and Schweigert,
*Davydov–Yetter cohomology and relative homological algebra*, §4.
It works without a characteristic-zero assumption. In particular the
resolution is constructed independently of any rigidity theorem.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter
open CategoryTheory MonoidalCategory Limits
open Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FusionCenter.centerRigid

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
  [MultifusionCategory k C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
local notation "Z" => RelativeCenter F
local notation "U" => RelativeCenter.forget F
local notation "I" => FusionCategory.centralInduction k C
local notation "a" => FusionCategory.centralInductionAdjunction k C

/-- The relative coinduced unit `A = F(I(𝟙))` with the transported crossing. -/
def coinducedUnit : Z :=
  (RelativeCenter.push F).obj ((I).obj (𝟙_ C))

/-- The point `𝟙 → A` is obtained from the central adjunction unit. -/
def coaugmentation : 𝟙_ Z ⟶ coinducedUnit k F :=
  (RelativeCenter.pushUnitIso F).hom ≫
    (RelativeCenter.push F).map ((a).unit.app (𝟙_ (Center C)))

/-- Forgetting the crossing gives a canonical projection `U A → 𝟙`. -/
def projection : (coinducedUnit k F).1 ⟶ 𝟙_ D :=
  F.map ((a).counit.app (𝟙_ C)) ≫ (εIso F).inv

@[simp] theorem coaugmentation_projection :
    (coaugmentation k F).f ≫ projection k F = 𝟙 (𝟙_ D) := by
  change ((εIso F).hom ≫ F.map ((Center.forget C).map ((a).unit.app (𝟙_ (Center C))))) ≫
    F.map ((a).counit.app ((Center.forget C).obj (𝟙_ (Center C)))) ≫ (εIso F).inv = _
  erw [Category.assoc, ← F.map_comp_assoc, (a).left_triangle_components (𝟙_ (Center C)),
    F.map_id, Category.id_comp, Iso.hom_inv_id]

/-- The endofunctor of the cobar construction is `X ↦ X ⊗ A`. -/
abbrev step := tensorRight (coinducedUnit k F)

/-- At `X` the coaugmentation is `ρ⁻¹ ≫ X ◁ u`. -/
abbrev point : 𝟭 Z ⟶ step k F := Cobar.point (coaugmentation k F)

variable [Preadditive D] [MonoidalPreadditive D]

/-- The resolution is split after forgetting to `D`, in any characteristic. -/
def forgetSplitting : Cobar.Splitting (point k F) (U) where
  r := Functor.whiskerLeft (U)
    ((tensoringRight D).map (projection k F) ≫ (rightUnitorNatIso D).hom)
  retract X := by
    change ((ρ_ X.1).inv ≫ X.1 ◁ (coaugmentation k F).f) ≫
      X.1 ◁ projection k F ≫ (ρ_ X.1).hom = 𝟙 _
    rw [Category.assoc, ← whiskerLeft_comp_assoc, coaugmentation_projection,
      whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]

variable [Linear k D] [MonoidalLinear k D] [F.Additive] [F.Linear k]
  [∀ X Y : D, Module.Finite k (X ⟶ Y)]

/-- The adjunction identifies arrows into `A` with ordinary maps `U(P) ⟶ 𝟙`. -/
def coinducedUnitEquiv (P : Z) : (P ⟶ coinducedUnit k F) ≃ (P.1 ⟶ 𝟙_ D) := by
  let := Semisimple.isRightAdjoint k F (IsMultifusionCategory.semisimple (k := k))
  exact (RelativeCenter.inductionHomEquiv (Adjunction.ofIsRightAdjoint F) P (a) (𝟙_ C)).trans
    ((Iso.refl P.1).homCongr (εIso F).symm)

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- Every `U`-split mono admits extensions into `A`. -/
theorem injective_coinducedUnit : IsInjectiveRelativeTo (U) (coinducedUnit k F) := by
  intro P Q j hj f
  let := Semisimple.isRightAdjoint k F (IsMultifusionCategory.semisimple (k := k))
  let : IsSplitMono j.f := hj
  exact RelativeCenter.extend_induction (Adjunction.ofIsRightAdjoint F) P (a) j (V := 𝟙_ C) f

/-- Right duals propagate through `Q ↦ Q ⊗ A` via the central dual of `I(𝟙)`. -/
@[instance_reducible] def termRightDual (Q : Z) [HasRightDual Q] (n : ℕ) :
    HasRightDual (Cobar.term (step k F) Q n) := by
  let B := (I).obj (𝟙_ C)
  let hA : HasRightDual (coinducedUnit k F) :=
    { rightDual := (RelativeCenter.push F).obj (Bᘁ),
      exact := mapExactPairing (RelativeCenter.push F) B (Bᘁ) }
  induction n with
  | zero => exact inferInstanceAs (HasRightDual Q)
  | succ n ih =>
    let X : Z := Cobar.term (step k F) Q n
    exact @hasRightDualTensor (RelativeCenter F) _ _ X (coinducedUnit k F) ih hA

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- The `n`-th unaugmented term `Q ⊗ A^⊗(n+1)` is relatively injective. -/
theorem injective_term (Q : Z) [HasRightDual Q] (n : ℕ) :
    IsInjectiveRelativeTo (U) (Cobar.term (step k F) Q (n+1)) := by
  let X : Z := Cobar.term (step k F) Q n
  let hX : HasRightDual X := termRightDual k F Q n
  refine @IsInjectiveRelativeTo.tensorLeft (RelativeCenter F) D _ _ _ (U) _
    (injective_coinducedUnit k F) X hX ?_
  intro P R j hj
  exact inferInstanceAs (IsSplitMono ((tensorLeft hX.rightDual.1).map ((U).map j)))

/-- The relative Ext complex computing `Hⁿ_DY(F,P,Q)`. -/
abbrev complex (P Q : Z) := Cobar.complex k P Q (point k F)

/-- Davydov–Yetter cohomology `Extⁿ_{Z(F),D}(P,Q)` with relative central coefficients. -/
abbrev withCoefficients (P Q : Z) (n : ℕ) := (complex k F P Q).homology n

/-- The ordinary deformation cohomology uses the relative tensor unit twice. -/
abbrev cohomology (n : ℕ) := withCoefficients k F (𝟙_ Z) (𝟙_ Z) n

end CatLib.DavydovYetter
