/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:59:23 +08:00
-/
module
public import CatLib.CategoryTheory.Bicategory.AdjunctionMonad
public import CatLib.TensorCategory.Module.SeparabilitySection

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
  /-- The chosen bimodule section of multiplication. -/
  section_ : @SeparabilitySection _ _ _ e monad

namespace SeparableMonad
variable (s : SeparableMonad e)

/-- The specified section witnesses separability in CatLib's algebra API. -/
theorem isSeparable : letI := s.monad; IsSeparableAlgebraObject e :=
  letI := s.monad
  s.section_.isSeparable

/-- Forgetting the unit of a separable monad gives a 2-condensation monad.
Its comultiplication is precisely the chosen section `s.section_.sec`. -/
def toCondensationMonad : CondensationMonad e :=
  letI := s.monad
  { mul := s.monad.mul
    comul := s.section_.sec
    assoc := s.monad.mul_assoc
    left_linear := s.section_.bimodule.1
    right_linear := s.section_.bimodule.2
    special := s.section_.sec_mul }

end SeparableMonad

/-- A unit `η : 𝟙 X ⟶ e` for the underlying multiplication promotes a
2-condensation monad to a separable monad without choosing a counit. -/
def CondensationMonad.withUnit (m : CondensationMonad e) (η : 𝟙 X ⟶ e)
    (left : η ▷ e ≫ m.mul = (λ_ e).hom) (right : e ◁ η ≫ m.mul = (ρ_ e).hom) :
    SeparableMonad e :=
  letI alg : MonObj e := {
    one := η
    mul := m.mul
    one_mul := left
    mul_one := right
    mul_assoc := m.assoc }
  ⟨alg, ⟨m.comul, ⟨m.left_linear, m.right_linear⟩, m.special⟩⟩

/-- Separability of a monad is exactly existence of a 2-condensation
structure with its prescribed multiplication. -/
theorem separable_iff_exists_condensationMonad (e : X ⟶ X) [m : MonObj e] :
    IsSeparableAlgebraObject e ↔ ∃ c : CondensationMonad e, c.mul = m.mul := by
  constructor
  · rintro ⟨d, lin, sp⟩
    exact ⟨(SeparableMonad.mk m ⟨d, lin, sp⟩).toCondensationMonad, rfl⟩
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

/-- Forgetting the unit preserves the multiplication induced by the counit. -/
theorem mul_eq : a.toCondensation.mul = a.toAdjunction.monadMulHom := by
  dsimp only [toCondensation, Condensation.mul, Bicategory.Adjunction.monadMulHom]
  bicategory

/-- The monad of the adjunction has unit `a.unit`, multiplication given
by the counit, and a bimodule section given by `a.section_`. -/
def toSeparableMonad : SeparableMonad (f ≫ g) :=
  a.toCondensation.toCondensationMonad.withUnit a.unit
    (by
      change a.unit ▷ (f ≫ g) ≫ a.toCondensation.mul = _
      rw [a.mul_eq]
      exact a.toAdjunction.unit_whiskerRight_monadMulHom)
    (by
      change (f ≫ g) ◁ a.unit ≫ a.toCondensation.mul = _
      rw [a.mul_eq]
      exact a.toAdjunction.whiskerLeft_unit_monadMulHom)

/-- A section of the counit produces a bimodule section of monad multiplication. -/
theorem _root_.CategoryTheory.Bicategory.Adjunction.isSeparable_of_counit_section
    (adj : Bicategory.Adjunction f g) {s : 𝟙 Y ⟶ g ≫ f} (hs : s ≫ adj.counit = 𝟙 _) :
    letI := adj.toMonObj
    IsSeparableAlgebraObject (f ≫ g) := by
  let _ := adj.toMonObj
  let a : SeparableAdjunction f g := ⟨adj, s, hs⟩
  exact (separable_iff_exists_condensationMonad _).2
    ⟨a.toCondensation.toCondensationMonad, a.mul_eq⟩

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
  /-- The comparison as a splitting of the underlying monad. -/
  splitting : @MonadSplitting B _ X target e m f g
  /-- A chosen section of the counit. -/
  split : SplitEpi splitting.adj.counit

namespace SeparableSplitting
variable {m : MonObj e}

/-- Package a separable adjunction that realizes a given multiplication. -/
def ofAdjunction (m : MonObj e) (a : SeparableAdjunction f g) (i : f ≫ g ≅ e)
    (h : a.toCondensation.mul ≫ i.hom = i.hom ▷ (f ≫ g) ≫ e ◁ i.hom ≫ m.mul) :
    SeparableSplitting m :=
  letI := m
  ⟨Y, f, g, ⟨a.toAdjunction, i, by rw [a.mul_eq] at h; exact h⟩,
    ⟨a.section_, a.section_counit⟩⟩

variable (s : SeparableSplitting m)

/-- The adjunction with its specified section of the counit. -/
def adj : SeparableAdjunction s.f s.g :=
  letI := m
  SeparableAdjunction.ofSplitEpi s.splitting.adj s.split

include s in
/-- Transport the bimodule section of the induced monad through the comparison. -/
theorem isSeparable : letI := m; IsSeparableAlgebraObject e := by
  let _ := m
  let _ := s.splitting.adj.toMonObj
  let _ := s.splitting.isMonHom
  exact IsSeparableAlgebraObject.of_iso s.splitting.ψ
    (s.splitting.adj.isSeparable_of_counit_section s.split.id)

end SeparableSplitting

/-- A separable adjunction splits its own monad by the identity isomorphism. -/
def SeparableAdjunction.splitting (a : SeparableAdjunction f g) :
    SeparableSplitting a.toSeparableMonad.monad :=
  .ofAdjunction _ a (Iso.refl _) (by
    change a.toCondensation.mul ≫ 𝟙 (a.toCondensation.f ≫ a.toCondensation.g) =
      𝟙 (f ≫ g) ▷ (f ≫ g) ≫ (f ≫ g) ◁ 𝟙 (f ≫ g) ≫ a.toCondensation.mul
    dsimp only [toCondensation]
    rw [Category.comp_id, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp])

end CatLib.TwoCategory
