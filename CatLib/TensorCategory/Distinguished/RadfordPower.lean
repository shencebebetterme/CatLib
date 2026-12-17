/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:35:54 +08:00
-/
module

public import CatLib.TensorCategory.Distinguished.RadfordPowerMap
public import CatLib.TensorCategory.Distinguished.RadfordPowerFinite
public import CatLib.TensorCategory.Distinguished.RadfordPowerCoherence
public import CatLib.TensorCategory.Distinguished.DoubleLeftDual
public import CatLib.CategoryTheory.Monoidal.Duality.DualPairings

/-! # A common tensor power of the double duals (EGNO 7.19.2)

Starting with F(X) ⊗ D ≅ D ⊗ G(X), move Fⁿ⁺¹(X) past one D, then
apply G to the previous crossing. The only object identifications needed
are G(D) ≅ D and G(𝟙) ≅ 𝟙. In particular the argument never replaces
composites of duals by strictly equal functors.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
namespace CatLib.Radford

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Iteration of an endofunctor, with each new application on the outside. -/
def power (F : C ⥤ C) : ℕ → (C ⥤ C)
  | 0 => 𝟭 C
  | n + 1 => power F n ⋙ F

/-- The tensorator obtained by iterating the given tensorator. -/
def powerTensor {F : C ⥤ C} (a : Tensorator F) : (n : ℕ) → Tensorator (power F n)
  | 0 => fun _ _ => Iso.refl _
  | n + 1 => composite (powerTensor a n) a

variable {F G : C ⥤ C} {a : Tensorator F} {b : Tensorator G} {D : C}

/-- A tensor functor fixing D and the unit also fixes all powers of D. -/
def powerImage (b : Tensorator G) (unit : G.obj (𝟙_ C) ≅ 𝟙_ C)
    (fixed : G.obj D ≅ D) : (n : ℕ) → G.obj (tensorPowerObject D n) ≅ tensorPowerObject D n
  | 0 => unit
  | n + 1 => (b D (tensorPowerObject D n)).symm ≪≫ (fixed ⊗ᵢ powerImage b unit fixed n)

/-- In degree zero the crossing is the canonical crossing of the tensor unit. -/
def zeroCrossing (a : Tensorator F) (b : Tensorator G) :
    Crossing (powerTensor a 0) (powerTensor b 0) (𝟙_ C) where
  iso X := ρ_ X ≪≫ (λ_ X).symm
  natural {X Y} f := by
    change f ▷ 𝟙_ C ≫ (ρ_ Y).hom ≫ (λ_ Y).inv =
      ((ρ_ X).hom ≫ (λ_ X).inv) ≫ (𝟙_ C) ◁ f
    monoidal
  tensor X Y := by
    dsimp only [power, powerTensor, Iso.refl_hom, Iso.trans_hom, Iso.symm_hom, Functor.id_obj]
    monoidal

/-- Iterated Radford crossing, with no finiteness hypothesis. -/
def Crossing.iterate (s : Crossing a b D) (h : Coherent b) (unit : G.obj (𝟙_ C) ≅ 𝟙_ C)
    (fixed : G.obj D ≅ D) :
    (n : ℕ) → Crossing (powerTensor a n) (powerTensor b n) (tensorPowerObject D n)
  | 0 => zeroCrossing a b
  | n + 1 =>
    (s.precompose (powerTensor a n)).comp
      (((s.iterate h unit fixed n).map h).transport (powerImage b unit fixed n))

/-- Any trivialization of Dⁿ produces an isomorphism of the two nth powers
compatible with their iterated tensorators. -/
theorem Crossing.power_iso (s : Crossing a b D) (h : Coherent b)
    (unit : G.obj (𝟙_ C) ≅ 𝟙_ C) (fixed : G.obj D ≅ D)
    {n : ℕ} (e : tensorPowerObject D n ≅ 𝟙_ C) :
    ∃ i : power F n ≅ power G n, ∀ X Y,
      (powerTensor a n X Y).hom ≫ i.hom.app (X ⊗ Y) =
        (i.hom.app X ⊗ₘ i.hom.app Y) ≫ (powerTensor b n X Y).hom := by
  let t := (s.iterate h unit fixed n).transport e
  exact ⟨t.toIso, t.toIso_tensor⟩

/-- A general form of EGNO 7.19.2. Only the target functor must preserve
the fixed object and the unit, with associative, natural tensor comparison. -/
theorem Crossing.exists_power_iso [HasZeroMorphisms C] [Simple (𝟙_ C)] [Finite (SimpleClass C)]
    (s : Crossing a b D) (hD : IsTensorInvertible D) (h : Coherent b)
    (unit : G.obj (𝟙_ C) ≅ 𝟙_ C) (fixed : G.obj D ≅ D) :
    ∃ n : ℕ, 0 < n ∧ ∃ i : power F n ≅ power G n, ∀ X Y,
      (powerTensor a n X Y).hom ≫ i.hom.app (X ⊗ Y) =
        (i.hom.app X ⊗ₘ i.hom.app Y) ≫ (powerTensor b n X Y).hom := by
  obtain ⟨n, hn, ⟨e⟩⟩ := hD.exists_tensorPower_iso_unit
  exact ⟨n, hn, s.power_iso h unit fixed e⟩

section Duals

variable [RigidCategory C]

/-- The left dual applied twice, with the usual reversal of the tensor factors. -/
abbrev leftTensorator (C : Type*) [Category* C] [MonoidalCategory C] [LeftRigidCategory C] :
    Tensorator (doubleLeftDual C) := fun X Y => doubleLeftDualTensor X Y

/-- The analogous comparison using right duals. -/
abbrev rightTensorator (C : Type*) [Category* C] [MonoidalCategory C] [RightRigidCategory C] :
    Tensorator (doubleDual C) := fun X Y => doubleDualTensor X Y

/-- EGNO Corollary 7.19.2 from the twisted tensor crossing of Theorem 7.19.1.
The simple classes need only be finite, and the category need not be semisimple. -/
theorem exists_doubleDual_power_iso [HasZeroMorphisms C] [Simple (𝟙_ C)] [Finite (SimpleClass C)]
    (hD : IsTensorInvertible D)
    (s : ∀ X, (doubleLeftDual C).obj X ⊗ D ≅ D ⊗ (doubleDual C).obj X)
    (sn : ∀ {X Y} (f : X ⟶ Y), (doubleLeftDual C).map f ▷ D ≫ (s Y).hom =
      (s X).hom ≫ D ◁ (doubleDual C).map f)
    (st : ∀ X Y, (doubleLeftDualTensor X Y).hom ▷ D ≫ (s (X ⊗ Y)).hom =
      (α_ _ _ _).hom ≫ (doubleLeftDual C).obj X ◁ (s Y).hom ≫ (α_ _ _ _).inv ≫
        (s X).hom ▷ (doubleDual C).obj Y ≫ (α_ _ _ _).hom ≫ D ◁ (doubleDualTensor X Y).hom) :
    ∃ n : ℕ, 0 < n ∧ ∃ i : power (doubleLeftDual C) n ≅ power (doubleDual C) n, ∀ X Y,
      (powerTensor (leftTensorator C) n X Y).hom ≫ i.hom.app (X ⊗ Y) =
        (i.hom.app X ⊗ₘ i.hom.app Y) ≫ (powerTensor (rightTensorator C) n X Y).hom := by
  let t : Crossing (leftTensorator C) (rightTensorator C) D := ⟨s, sn, st⟩
  have h : Coherent (rightTensorator C) :=
    ⟨fun f g => FusionCenter.doubleDualTensor_natural f g, doubleDualTensor_associativity⟩
  let fixed : (doubleDual C).obj D ≅ D :=
    ((hD.dual (Dᘁ : C)).dualIso D ((Dᘁ : C)ᘁ : C)).symm
  exact t.exists_power_iso hD h FusionCenter.doubleDualUnit.symm fixed

end Duals
end CatLib.Radford
