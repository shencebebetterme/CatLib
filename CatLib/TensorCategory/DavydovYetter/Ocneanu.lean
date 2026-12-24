/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:40:22 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.RelativeExt
public import CatLib.TensorCategory.Center.RelativeRigid
public import CatLib.TensorCategory.DavydovYetter.SplitCoefficient
public import CatLib.CategoryTheory.Homological.Bar.Injective
public import CatLib.CategoryTheory.Abelian.DeligneSemisimple
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Ocneanu rigidity for a multifusion source

In GHS Corollary 3.18 the source and the target are semisimple
finite tensor categories, with no simplicity hypothesis on the
units. The argument through relative injectivity allows any locally
finite multitensor category as target.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
  [MultifusionCategory k C] [MultitensorCategory k D]
  (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k]

/-- Semisimplicity of the source supplies the exactness needed
to construct the relative centralizer. -/
def centralizer : HopfDouble.Relative F := by
  let (X : C) := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) X
  let := (exact_of_all_projective F).2
  exact HopfDouble.finiteRelative k F

local notation "a" => FusionCategory.centralInductionAdjunction k C

variable (A B : RelativeCenter F)

theorem vanishing_of_split [IsSplitMono ((a).unit.app (𝟙_ (Center C)))]
    (p : HopfDouble.Relative F) {n : ℕ} (hn : 0 < n) :
    IsZero ((complex k p A B).homology n) := by
  have h := (CatLib.Bar.resolution p.adjunction A).isZero_of_injective
    (injective_of_split k F B) k hn
  let := ModuleCat.subsingleton_of_isZero h
  let := (relativeExtEquiv k p A B n).symm.injective.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

/-- GHS Corollary 3.18 in all positive degrees with arbitrary coefficients. -/
theorem ocneanu [CharZero k] {n : ℕ} (hn : 0 < n) :
    IsZero ((complex k (centralizer k F) A B).homology n) := by
  let := FusionCategory.centralInductionUnit_split k (𝟙_ (Center C))
  exact vanishing_of_split k F A B _ hn

end CatLib.DavydovYetter.Bar
