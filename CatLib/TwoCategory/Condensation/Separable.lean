/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:59:23 +08:00
-/
module

public import CatLib.TwoCategory.Condensation.Induced
public import CatLib.TensorCategory.Module.SeparableAlgebra

/-! # Separable monads and separable adjunctions

Use the existing `MonObj` in `EndMonoidal X` as a monad. A separable
monad carries a chosen bimodule section of its multiplication. Forgetting
the unit gives a 2-condensation monad. A separable splitting only compares
the monads, so it need not identify two chosen bimodule sections.

See Douglas–Reutter, *Fusion 2-categories and a state-sum invariant for
4-manifolds*, Definitions 1.3.1–1.3.3.
-/

@[expose] public section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory
universe w v u
variable {B : Type u} [Bicategory.{w,v} B] {X Y : B} {e : X ⟶ X} {f : X ⟶ Y} {g : Y ⟶ X}

/-- A monad with a specified bimodule section `comul : e ⟶ e ≫ e` of its
multiplication in the endomorphism monoidal category. -/
structure SeparableMonad (e : X ⟶ X) where
  /-- A monad is a monoid object in `EndMonoidal X`. -/
  monad : MonObj e
  /-- The chosen section of `monad.mul`. -/
  comul : e ⟶ e ≫ e
  /-- The section preserves both regular actions. -/
  bimodule : letI := monad; IsBimoduleComultiplication comul
  /-- Inserting and multiplying gives `𝟙 e`. -/
  special : comul ≫ monad.mul = 𝟙 e

namespace SeparableMonad
variable (s : SeparableMonad e)

/-- The specified section witnesses separability in CatLib's algebra API. -/
theorem isSeparable : letI := s.monad; IsSeparableAlgebraObject e :=
  ⟨s.comul, s.bimodule, s.special⟩

/-- Forgetting the unit of a separable monad gives a 2-condensation monad.
Its comultiplication is precisely the chosen section `s.comul`. -/
def toCondensationMonad : CondensationMonad e where
  mul := s.monad.mul
  comul := s.comul
  assoc := s.monad.mul_assoc
  left_linear := s.bimodule.1
  right_linear := s.bimodule.2
  special := s.special

end SeparableMonad

/-- A unit `η : 𝟙 X ⟶ e` for the underlying multiplication promotes a
2-condensation monad to a separable monad without choosing a counit. -/
def CondensationMonad.withUnit (m : CondensationMonad e) (η : 𝟙 X ⟶ e)
    (left : η ▷ e ≫ m.mul = (λ_ e).hom) (right : e ◁ η ≫ m.mul = (ρ_ e).hom) :
    SeparableMonad e where
  monad := {
    one := η
    mul := m.mul
    one_mul := left
    mul_one := right
    mul_assoc := m.assoc }
  comul := m.comul
  bimodule := ⟨m.left_linear, m.right_linear⟩
  special := m.special

/-- Separability of a monad is exactly existence of a 2-condensation
structure with its prescribed multiplication. -/
theorem separable_iff_exists_condensationMonad (e : X ⟶ X) [m : MonObj e] :
    IsSeparableAlgebraObject e ↔ ∃ c : CondensationMonad e, c.mul = m.mul := by
  constructor
  · rintro ⟨d, lin, sp⟩
    exact ⟨(SeparableMonad.mk m d lin sp).toCondensationMonad, rfl⟩
  · rintro ⟨c, eq⟩
    have l := c.left_linear
    have r := c.right_linear
    have sp := c.special
    rw [eq] at l r sp
    exact ⟨c.comul, ⟨l, r⟩, sp⟩

/-- An adjunction with a specified right inverse `section_ : 𝟙 Y ⟶ g ≫ f`
to its counit. -/
structure SeparableAdjunction (f : X ⟶ Y) (g : Y ⟶ X) extends Bicategory.Adjunction f g where
  /-- The chosen section of the counit. -/
  section_ : 𝟙 Y ⟶ g ≫ f
  /-- The counit retracts its section. -/
  section_counit : section_ ≫ counit = 𝟙 (𝟙 Y)

namespace SeparableAdjunction
variable (a : SeparableAdjunction f g)

/-- Equip an adjunction `f ⊣ g` with a splitting of its counit. -/
def ofSplitEpi (adj : Bicategory.Adjunction f g) (s : SplitEpi adj.counit) :
    SeparableAdjunction f g := ⟨adj, s.section_, s.id⟩

/-- Forgetting the unit leaves a 2-condensation with projection the counit. -/
def toCondensation : Condensation X Y where
  f := f
  g := g
  retraction := ⟨a.section_, a.counit, a.section_counit⟩

/-- The left unit law on `f ≫ g` is the left triangle whiskered by `g`. -/
theorem one_mul : a.unit ▷ (f ≫ g) ≫ a.toCondensation.mul = (λ_ (f ≫ g)).hom := by
  dsimp only [toCondensation, Condensation.mul]
  calc
    _ = 𝟙 _ ⊗≫ leftZigzag a.unit a.counit ▷ g ⊗≫ 𝟙 _ := by
      dsimp only [leftZigzag]
      bicategory
    _ = _ := by rw [a.left_triangle]; bicategory

/-- The right unit law on `f ≫ g` is the right triangle whiskered by `f`. -/
theorem mul_one : (f ≫ g) ◁ a.unit ≫ a.toCondensation.mul = (ρ_ (f ≫ g)).hom := by
  dsimp only [toCondensation, Condensation.mul]
  calc
    _ = 𝟙 _ ⊗≫ f ◁ rightZigzag a.unit a.counit ⊗≫ 𝟙 _ := by
      dsimp only [rightZigzag]
      bicategory
    _ = _ := by rw [a.right_triangle]; bicategory

/-- The monad of the adjunction has unit `a.unit`, multiplication given
by the counit, and a bimodule section given by `a.section_`. -/
def toSeparableMonad : SeparableMonad (f ≫ g) :=
  a.toCondensation.toCondensationMonad.withUnit a.unit a.one_mul a.mul_one

end SeparableAdjunction

/-- A separable splitting of `m` consists of a separable adjunction and
an isomorphism from its induced monad to `m`. -/
structure SeparableSplitting (m : MonObj e) where
  /-- The splitting object. -/
  target : B
  /-- The left adjoint into the splitting object. -/
  f : X ⟶ target
  /-- The right adjoint out of the splitting object. -/
  g : target ⟶ X
  /-- A choice of adjunction with a split counit. -/
  adj : SeparableAdjunction f g
  /-- The underlying comparison `f ≫ g ≅ e`. -/
  iso : f ≫ g ≅ e
  /-- The comparison respects the units. -/
  unit : adj.unit ≫ iso.hom = m.one
  /-- The comparison respects the multiplications. -/
  mul : adj.toCondensation.mul ≫ iso.hom = iso.hom ▷ (f ≫ g) ≫ e ◁ iso.hom ≫ m.mul

/-- A monad with a separable splitting is separable. Transport the
whiskered section of the counit through the comparison isomorphism. -/
theorem SeparableSplitting.isSeparable {m : MonObj e} (s : SeparableSplitting m) :
    letI := m; IsSeparableAlgebraObject e := by
  let := m
  let := s.adj.toSeparableMonad.monad
  let : IsMonHom s.iso.hom := {
    one_hom := s.unit
    mul_hom := by
      change s.adj.toCondensation.mul ≫ s.iso.hom =
        (s.iso.hom ▷ (s.f ≫ s.g) ≫ e ◁ s.iso.hom) ≫ m.mul
      rw [Category.assoc, s.mul] }
  exact IsSeparableAlgebraObject.of_iso s.iso s.adj.toSeparableMonad.isSeparable

/-- A separable adjunction splits its own monad by the identity isomorphism. -/
def SeparableAdjunction.splitting (a : SeparableAdjunction f g) :
    SeparableSplitting a.toSeparableMonad.monad where
  target := Y
  f := f
  g := g
  adj := a
  iso := Iso.refl _
  unit := Category.comp_id _
  mul := by
    change a.toCondensation.mul ≫ 𝟙 (a.toCondensation.f ≫ a.toCondensation.g) =
      𝟙 (f ≫ g) ▷ (f ≫ g) ≫ (f ≫ g) ◁ 𝟙 (f ≫ g) ≫ a.toCondensation.mul
    dsimp only [toCondensation]
    rw [Category.comp_id, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp]

end CatLib.TwoCategory
