/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:07:32 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.ReadNormalization
public import CatLib.TensorCategory.DavydovYetter.NormalizedFactorization
public import CatLib.TensorCategory.DavydovYetter.DegenerateCycle
public import CatLib.TensorCategory.DavydovYetter.UnitExtensions
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The unit-input criterion for FGS Lemma 4.11

A positive-degree DY cocycle factors into degree-one cocycles
if and only if every component involving a unit argument vanishes.
Every class has such a representative.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
variable {C : Type u} {D : Type*} [Category* C] [Category.{v} D] [MonoidalCategory D]
  {F : C ⥤ D}

variable (k : Type*) [CommRing k] [MonoidalCategory C] [F.Monoidal]
  [Abelian D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
  [LeftRigidCategory C] [RigidCategory D]
  (p : HopfDouble.Relative F) (A B E : RelativeCenter F)

local notation "G" => comonad p
local notation "R" => CatLib.Bar.augmented (Comonad.ε (comonad p))

variable (m n : ℕ)
local notation "H" => fun X Y n => HomologicalComplex.homology (complex k p X Y) n
local notation "L" => CatLib.Bar.resolution (HopfDouble.Relative.adjunction p)

theorem normalized_iff_unitInputs (f : cycles k p A E n) :
    Normalized k p A E n f ↔ UnitInputs f.val.val := by
  obtain ⟨f, rfl⟩ := (cyclesEquiv k p A E n).surjective f
  rw [normalized_comparison, cyclesEquiv_apply, read_unitInputs_iff]

/-- Exact criterion in the multilinear variables of FGS §4.4. -/
theorem oneProduct_iff_unitInputs (hn : 0 < n) (f : cycles k p A E n) :
    OneProduct k p A n E f ↔ UnitInputs f.val.val :=
  (oneProduct_iff_normalized k p A E n hn f).trans (normalized_iff_unitInputs k p A E n f)

theorem unitInputs_representative (x : H A E n) :
    ∃ f : cycles k p A E n, UnitInputs f.val.val ∧ classOf k p A E n f = x := by
  obtain ⟨f, h, rfl⟩ := normalized_representative k p A E n x
  exact ⟨f, (normalized_iff_unitInputs k p A E n f).mp h, rfl⟩

end CatLib.DavydovYetter.Bar

namespace CatLib.DavydovYetter.Bar
open CategoryTheory Limits MonoidalCategory
variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
  [FiniteMultitensorCategory k C] [FiniteTensorCategory k D]
  (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] [PreservesFiniteColimits F]

local notation "J" => 𝟙_ (RelativeCenter F)
local notation "r" => HopfDouble.finiteRelative k F

/-- A counterexample to literal factorization satisfying the finiteness
hypotheses of FGS, even for trivial coefficients in degree two. -/
theorem unit_counterexample :
    ∃ f : cycles k (r) (J) (J) 2,
      classOf k (r) (J) (J) 2 f = 0 ∧ ¬ OneProduct k (r) (J) 2 (J) f := by
  let := simple_unit k F
  exact ⟨_, degenerateCycle_class k (r) (J), degenerateCycle_not_oneProduct k (r) (J)
    (id_nonzero _)⟩

end CatLib.DavydovYetter.Bar
