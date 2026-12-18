/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:01:22 +08:00
-/
module

public import CatLib.FusionCategory.Braid.NeutralCriterion
public import CatLib.FusionCategory.Braid.IsotropicImage
public import CatLib.GroupTheory.FourSquaresPairing

/-! # Neutral central objects with monodromy blocks permuted by the grading -/

@[expose] public section
noncomputable section
namespace CatLib.DiagonalBraid
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open FusionCenter FusionGrading
attribute [local instance] neutralFusionCategory Abelian.hasFiniteBiproducts
universe u
variable {k G A : Type u} [Field k] [IsAlgClosed k] [Group G]
    [CommGroup A] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {γ : FusionGrading k C G}

/-- Nonzero orthogonal projectors on a neutral central object. Crossing
a homogeneous strand permutes the projectors. Their pairwise double
braidings are the entries of a nonsingular bicharacter. -/
structure Blocks (γ : FusionGrading k C G) (A : Type u) [CommGroup A] where
  Y : Center C
  neutral : γ.neutralCarriers Y
  p : A → (Y.1 ⟶ Y.1)
  nz (i : A) : p i ≠ 0
  idem (i : A) : p i ≫ p i = p i
  orth (i j : A) : i ≠ j → p i ≫ p j = 0
  perm (g : G) : A ≃* A
  one (i : A) : perm 1 i = i
  move {g : G} {X : C} (hx : γ.component k C g X) (i : A) :
    p i ▷ X ≫ (Y.2.β X).hom = (Y.2.β X).hom ≫ X ◁ p (perm g i)
  b : A →* A →* kˣ
  sep (i j : A) : (∀ l, b i l = b j l) → i = j
  eigen (i j : A) : (p i ⊗ₘ p j) ≫ (Y.2.β Y.1).hom ≫ (Y.2.β Y.1).hom =
    (b i j : k) • (p i ⊗ₘ p j)

namespace Blocks
variable (B : Blocks γ A)
local notation "H" => γ.neutralRestriction

def object : γ.neutralCarriers.FullSubcategory := ⟨B.Y,B.neutral⟩

/-- The individual projectors are central after restriction. -/
def cut (i : A) : (H).obj B.object ⟶ (H).obj B.object :=
  ⟨(γ.component k C 1).homMk (B.p i),fun X => (γ.component k C 1).hom_ext (by
    have h := B.move X.property i
    rw [B.one] at h
    exact h)⟩

variable {I : Type*} [Fintype I] (a : I ↪ A)

theorem fix (i : I) : B.p (a i) ≫ (∑ j, B.p (a j)) = B.p (a i) := by
  rw [Preadditive.comp_sum,Finset.sum_eq_single i,B.idem]
  · exact fun j _ ne => B.orth _ _ (a.injective.ne ne.symm)
  · simp

/-- Summing over a stable set gives an endomorphism in the whole center. -/
def projector (stable : ∀ g, ∃ e : Equiv.Perm I, ∀ i, B.perm g (a i) = a (e i)) :
    B.Y ⟶ B.Y where
  f := ∑ i, B.p (a i)
  comm X := by
    apply Semisimple.map_ext_simple (tensorLeft B.Y.1)
      (IsMultifusionCategory.semisimple (k := k) X)
    intro l f
    obtain ⟨e,h⟩ := stable (γ.degree l)
    have hl := (γ.component_simple_rep _ l).mpr rfl
    have m : (∑ i, B.p (a i)) ▷ l.rep ≫ (B.Y.2.β l.rep).hom =
        (B.Y.2.β l.rep).hom ≫ l.rep ◁ (∑ i, B.p (a i)) := by
      rw [sum_whiskerRight,Preadditive.sum_comp]
      simp_rw [B.move hl,h]
      rw [Equiv.sum_comp e (fun i => (B.Y.2.β l.rep).hom ≫ l.rep ◁ B.p (a i)),
        ← Preadditive.comp_sum,← whiskerLeft_sum]
    change B.Y.1 ◁ f ≫ _ = B.Y.1 ◁ f ≫ _
    rw [whisker_exchange_assoc,B.Y.2.naturality,← Category.assoc,m,
      Category.assoc,whisker_exchange,← Category.assoc,← Category.assoc,
      B.Y.2.naturality,Category.assoc]

theorem projector_idem (stable : ∀ g, ∃ e : Equiv.Perm I, ∀ i, B.perm g (a i) = a (e i)) :
    B.projector a stable ≫ B.projector a stable = B.projector a stable := by
  apply Center.ext
  change (∑ i, B.p (a i)) ≫ (∑ i, B.p (a i)) = _
  rw [Preadditive.sum_comp]
  simp_rw [B.fix a]
  rfl

end Blocks

end CatLib.DiagonalBraid
