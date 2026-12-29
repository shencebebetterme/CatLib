/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:28:58 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.Linear
public import CatLib.FusionCategory.Grading.TaggedModels
public import CatLib.FusionCategory.Grading.Extension
public import CatLib.FusionCategory.Grading.ComponentBimodule

/-! # Finite models for the two homogeneous pieces -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] {f : C}
variable {L : C → Prop} [Gluing L] (hf : L f)
namespace Piece
local notation "P" => Piece hf


abbrev Group := Multiplicative (ZMod 2)
def tag (b : Bool) : Group := Multiplicative.ofAdd (if b then 1 else 0)
def bit (g : Group) : Bool := decide (g ≠ 1)
theorem bit_tag : ∀ b, bit (tag b) = b := by decide
theorem tag_bit : ∀ g, tag (bit g) = g := by decide

def deg (X : Piece hf) : Group := tag X.odd

theorem mul (X Y : Piece hf) : deg hf (X ⊗ Y) = deg hf X * deg hf Y := by
  change tag (X.odd ^^ Y.odd) = tag X.odd * tag Y.odd
  cases X.odd <;> cases Y.odd <;> decide

theorem orthogonal {X Y : Piece hf} (g : X ⟶ Y) (a : deg hf X ≠ deg hf Y) : g = 0 :=
  off (mt (congrArg tag) a) g

variable [Fintype (SimpleClass C)]

def grade : FusionGrading ℂ C ℂˣ := by
  let d (i : SimpleClass C) := sign (parity hf i.rep).choose
  have spec (i : SimpleClass C) : ScalarMonodromy (d i) f i.rep := (parity hf i.rep).choose_spec
  refine ⟨d,fun i j l n => ?_⟩
  let := Gluing.simple hf
  obtain ⟨u,hu⟩ := (fusion_coeff_ne_zero_iff ℂ i j l).mp n
  let := mono_of_nonzero_from_simple hu
  let := (Gluing.invertible hf).isEquivalence_tensorLeft
  let : Mono (f ◁ u) := (tensorLeft f).map_mono u
  exact (spec l).unique (Simple.not_isZero f) (((spec i).tensor_right (spec j)).of_mono_right u)

theorem support (z : ℂˣ) (X : C) :
    (grade hf).component ℂ C z X ↔ ScalarMonodromy z f X := by
  have spec (i : SimpleClass C) : ScalarMonodromy ((grade hf).degree i) f i.rep :=
    (parity hf i.rep).choose_spec
  constructor
  · intro h
    apply Semisimple.map_ext_simple (tensorLeft f) (IsMultifusionCategory.semisimple (k := ℂ) X)
    intro i g
    by_cases u : g = 0
    · simp [u]
    have m := spec i
    rw [h i ⟨g,u⟩] at m
    change f ◁ g ≫ _ = f ◁ g ≫ _
    rw [← doubleBraiding_naturality_right,m,Linear.smul_comp,Linear.comp_smul,
      Category.id_comp,Category.comp_id]
  intro h i u
  obtain ⟨g,p⟩ := u
  let := Gluing.simple hf
  let := mono_of_nonzero_from_simple p
  let := (Gluing.invertible hf).isEquivalence_tensorLeft
  let : Mono (f ◁ g) := (tensorLeft f).map_mono g
  exact (spec i).unique (Simple.not_isZero f) (h.of_mono_right g)

def enter (g : Group) : (grade hf).Component (sign (bit g)) ⥤
    (GradedAdjoints.fiber (deg hf) g).FullSubcategory where
  obj X := ⟨⟨bit g,X.obj,(support hf _ _).mp X.property⟩,tag_bit _⟩
  map a := ObjectProperty.homMk (lift a.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

instance (g : Group) : (enter hf g).IsEquivalence where
  faithful := ⟨fun e => ((grade hf).component ℂ C _).hom_ext (congrArg (fun a => hom a.hom) e)⟩
  full := ⟨fun a => ⟨ObjectProperty.homMk (hom a.hom),rfl⟩⟩
  essSurj := ⟨by
    rintro ⟨⟨a,X,h⟩,e⟩
    change tag a = g at e
    subst g
    refine ⟨⟨X,(support hf _ _).mpr (by rw [bit_tag];exact h)⟩,?_⟩
    exact ⟨ObjectProperty.isoMk _ (iso (Iso.refl X))⟩⟩

def models (g : Group) : GradedAdjoints.FiniteModel ℂ
    (GradedAdjoints.fiber (deg hf) g).FullSubcategory where
  A := (grade hf).Component (sign (bit g))
  ss := (grade hf).componentSemisimple _
  equiv := (enter hf g).asEquivalence
  additive := { map_add := rfl }
  map_linear := { map_smul _ _ := rfl }

end Piece
end CatLib.Fermionic.Zest
