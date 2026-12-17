/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:10:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BendInverse
public import CatLib.FusionCategory.Frobenius.BendTensor
public import CatLib.FusionCategory.Frobenius.WordOperations

/-! # Typed rectangular Hom spaces on actual objects

A mark records a formal boundary with its evaluation. This allows
different words evaluating to the same object to retain their own
test maps and their own bases.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Contraction
open CategoryTheory MonoidalCategory BraidedCategory FusionCenter
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [Category* C] {k : Type} [Field k] [FusionCategory k C]
    [BraidedCategory C]
open scoped MonoidalCategory
variable {p : PivotalStructure C} {R : ExtraArrows C} {w : AbsoluteValue k ℝ≥0}
open Module Bundle
variable [IsAlgClosed k] {X Y U V : C} {n m l : ℕ}

structure Mark {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (X : C) where
  tag : Shape C
  eq : tag.eval = X

namespace Mark
variable (A : Mark X) (B : Mark Y) (D : Mark U) (E : Mark V)

def atom (X : C) : Mark X := ⟨.strand X,rfl⟩

def unit : Mark (𝟙_ C) := ⟨.one,rfl⟩

def prod : Mark (X ⊗ Y) := ⟨A.tag.prod B.tag,congrArg₂ (· ⊗ ·) A.eq B.eq⟩

def Good (p : PivotalStructure C) (R : ExtraArrows C) (w : AbsoluteValue k ℝ≥0)
    (f : X ⟶ Y) :=
  Expansion p R w A.tag B.tag (eqToHom A.eq ≫ f ≫ eqToHom B.eq.symm)

omit [IsAlgClosed k] in
theorem identity : A.Good A p R w (𝟙 _) := by
  obtain ⟨A,rfl⟩ := A
  simpa only [Good,eqToHom_refl,Category.id_comp] using Expansion.id (p := p) (R := R) (w := w) A

variable (p) (a : Basis (Fin n) k (X ⟶ Y))

def dualRow (i : Fin n) : Y ⟶ X := (BlockNorm.exists_trace_test p (a.coord i)).choose

omit [BraidedCategory C] in
theorem dualRow_spec (f : X ⟶ Y) (i : Fin n) :
    comparisonTrace k p.iso X (f ≫ dualRow p a i) = a.repr f i :=
  (BlockNorm.exists_trace_test p (a.coord i)).choose_spec f

def channel : Bundle C (Fin n) := by
  obtain ⟨A,rfl⟩ := A
  obtain ⟨B,rfl⟩ := B
  exact rect A B a (dualRow p a) p

variable {p}

theorem resolved [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular k)
    (hw : IsNonarchimedean w) :
    Resolved r.toBraidingTwist.toPivotal R w
      (∑ i : SimpleClass C, ribbonSimpleDimensionOver k r i ^ 2) (channel p A B a) := by
  obtain ⟨A,rfl⟩ := A
  obtain ⟨B,rfl⟩ := B
  exact resolved_rect A B a (dualRow p a) r hw hm (dualRow_spec p a)

theorem constant (f : X ⟶ Y) (hf : A.Good B p R w f) :
    ∃ F, Expansion p R w .one (channel p A B a).tag F ∧
      ∀ i, F ≫ (channel p A B a).row i = a.repr f i • 𝟙 (𝟙_ C) := by
  obtain ⟨A,rfl⟩ := A
  obtain ⟨B,rfl⟩ := B
  have h : Expansion p R w A B f := by
    simpa only [Good,eqToHom_refl,Category.id_comp,Category.comp_id] using hf
  refine ⟨_,Expansion.bend A B h,fun i => ?_⟩
  rw [← dualRow_spec p a]
  exact bent_comp_row k p _ _

end Mark
end CatLib.Frobenius.Contraction
