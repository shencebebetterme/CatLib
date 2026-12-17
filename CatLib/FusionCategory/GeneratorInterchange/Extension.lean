/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 14:55:20 +08:00
-/
module

public import CatLib.FusionCategory.GeneratorInterchange.Basic
public import CatLib.CategoryTheory.Semisimple.SimpleComponentIso
public import CatLib.TensorCategory.Basic
public import CatLib.FusionCategory.Grothendieck.SimpleMultiplicity

/-! # A tensorator from compatible comparisons on generators

First propagate the mixed squares to all simple outer objects using
tensor words. Normalization at the tensor unit identifies the two
resulting maps whenever both arguments are simple. Extending the maps
from simples gives the tensorator, whose pentagon is the mixed square.
-/

@[expose] public section
noncomputable section
namespace CatLib.GeneratorInterchange
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {C D : Type*} [Category* C] [Category* D]
    (k : Type*) [Field k] [IsAlgClosed k] [FusionCategory k C] [FusionCategory k D]
    {F : C ⥤ D} [F.Additive] [F.Linear k]

/-- Every simple is represented by a tensor word in the generators. -/
def Generates {ι : Type*} (G : ι → C) : Prop :=
  ∀ (P : C → Prop), P (𝟙_ C) → (∀ c, P (G c)) →
    (∀ A B, P A → P B → P (A ⊗ B)) →
    (∀ A B, P A → (A ≅ B) → P B) → ∀ i : SimpleClass C, P i.rep

variable (l : ∀ i : SimpleClass C, L F i.rep (F.obj i.rep))
    (r : ∀ i : SimpleClass C, R F i.rep (F.obj i.rep))
    (e : 𝟙_ D ≅ F.obj (𝟙_ C))
    (hl : ∀ i, (l i).norm e) (hr : ∀ i, (r i).norm e)
    (h : ∀ i j, Cross (l i) (r j))

private def extension (X : C) : F ⋙ tensorLeft (F.obj X) ≅ tensorLeft X ⋙ F :=
  Semisimple.isoOfSimpleComponents k (split_of_isAlgClosed C k)
    (IsMultifusionCategory.semisimple (k := k)) _ _ (fun j => (r j).app X)

private def μ (X Y : C) : F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y) :=
  (extension k r X).app Y

private theorem right (X : C) (i : SimpleClass C) : (μ k r X i.rep).hom = ((r i).app X).hom :=
  Semisimple.isoOfSimpleComponents_hom_app k (split_of_isAlgClosed C k)
    (IsMultifusionCategory.semisimple (k := k)) (F ⋙ tensorLeft (F.obj X))
    (tensorLeft X ⋙ F) (fun j => (r j).app X) i

@[reassoc]
private theorem natR (X : C) {Y Z : C} (f : Y ⟶ Z) :
    F.obj X ◁ F.map f ≫ (μ k r X Z).hom = (μ k r X Y).hom ≫ F.map (X ◁ f) :=
  (extension k r X).hom.naturality f

@[reassoc]
private theorem natL {X Y : C} (f : X ⟶ Y) (Z : C) :
    F.map f ▷ F.obj Z ≫ (μ k r Y Z).hom = (μ k r X Z).hom ≫ F.map (f ▷ Z) := by
  apply Semisimple.map_ext_simple (F ⋙ tensorLeft (F.obj X)) (IsMultifusionCategory.semisimple (k := k) Z)
  intro i a
  change F.obj X ◁ F.map a ≫ _ = F.obj X ◁ F.map a ≫ _
  rw [whisker_exchange_assoc,natR,natR_assoc,right,right,(r i).nat_assoc,
    ← F.map_comp,← F.map_comp,whisker_exchange]

include l e hl hr h in
private theorem left (i : SimpleClass C) (Y : C) : (μ k r i.rep Y).hom = ((l i).app Y).hom := by
  apply Semisimple.map_ext_simple (F ⋙ tensorLeft (F.obj i.rep)) (IsMultifusionCategory.semisimple (k := k) Y)
  intro j a
  change F.obj i.rep ◁ F.map a ≫ _ = F.obj i.rep ◁ F.map a ≫ _
  rw [natR,right,(l i).nat,(h i j).agree e (hl i) (hr j)]

include l e hl hr h in
private theorem assoc_left (i : SimpleClass C) (Y Z : C) :
    (μ k r i.rep Y).hom ▷ F.obj Z ≫ (μ k r (i.rep ⊗ Y) Z).hom ≫ F.map (α_ i.rep Y Z).hom =
    (α_ (F.obj i.rep) (F.obj Y) (F.obj Z)).hom ≫ F.obj i.rep ◁ (μ k r Y Z).hom ≫
      (μ k r i.rep (Y ⊗ Z)).hom := by
  apply Semisimple.map_ext_simple (F ⋙ tensorLeft (F.obj i.rep ⊗ F.obj Y))
    (IsMultifusionCategory.semisimple (k := k) Z)
  intro j a
  change (F.obj i.rep ⊗ F.obj Y) ◁ F.map a ≫ _ = (F.obj i.rep ⊗ F.obj Y) ◁ F.map a ≫ _
  rw [whisker_exchange_assoc,natR_assoc,← F.map_comp,associator_naturality_right,F.map_comp,
    associator_naturality_right_assoc,← whiskerLeft_comp_assoc,natR,whiskerLeft_comp,
    Category.assoc,natR]
  rw [left k l r e hl hr h,right,right,left k l r e hl hr h,(h i j).eq_assoc]

include l e hl hr h in
private theorem association (X Y Z : C) :
    (μ k r X Y).hom ▷ F.obj Z ≫ (μ k r (X ⊗ Y) Z).hom ≫ F.map (α_ X Y Z).hom =
    (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ F.obj X ◁ (μ k r Y Z).hom ≫
      (μ k r X (Y ⊗ Z)).hom := by
  apply Semisimple.map_ext_simple (F ⋙ tensorRight (F.obj Y) ⋙ tensorRight (F.obj Z))
    (IsMultifusionCategory.semisimple (k := k) X)
  intro i a
  change F.map a ▷ F.obj Y ▷ F.obj Z ≫ _ = F.map a ▷ F.obj Y ▷ F.obj Z ≫ _
  rw [← comp_whiskerRight_assoc,natL,comp_whiskerRight,Category.assoc,natL_assoc,
    ← F.map_comp,associator_naturality_left,F.map_comp,associator_naturality_left_assoc,
    ← whisker_exchange_assoc,natL]
  rw [← Category.assoc (μ k r (i.rep ⊗ Y) Z).hom,← Category.assoc,
    assoc_left k l r e hl hr h]
  simp only [Category.assoc]

include r e hr in
private theorem unit_left (X : C) :
    (λ_ (F.obj X)).hom = e.hom ▷ F.obj X ≫ (μ k r (𝟙_ C) X).hom ≫ F.map (λ_ X).hom := by
  apply Semisimple.map_ext_simple (F ⋙ tensorLeft (𝟙_ D)) (IsMultifusionCategory.semisimple (k := k) X)
  intro i a
  change 𝟙_ D ◁ F.map a ≫ _ = 𝟙_ D ◁ F.map a ≫ _
  have p := hr i
  unfold R.norm at p
  rw [leftUnitor_naturality,whisker_exchange_assoc,natR_assoc,right,
    ← F.map_comp,leftUnitor_naturality,F.map_comp,← p]
  simp only [Category.assoc]

include l e hl hr h in
private theorem unit_right (X : C) :
    (ρ_ (F.obj X)).hom = F.obj X ◁ e.hom ≫ (μ k r X (𝟙_ C)).hom ≫ F.map (ρ_ X).hom := by
  apply Semisimple.map_ext_simple (F ⋙ tensorRight (𝟙_ D)) (IsMultifusionCategory.semisimple (k := k) X)
  intro i a
  change F.map a ▷ 𝟙_ D ≫ _ = F.map a ▷ 𝟙_ D ≫ _
  have p := hl i
  unfold L.norm at p
  rw [rightUnitor_naturality,← whisker_exchange_assoc,natL_assoc,left k l r e hl hr h,
    ← F.map_comp,rightUnitor_naturality,F.map_comp,← p]
  simp only [Category.assoc]

include l e hl hr h in
private theorem of_simples : Nonempty F.Monoidal := by
  exact ⟨Functor.CoreMonoidal.toMonoidal {
    εIso := e
    μIso := μ k r
    μIso_hom_natural_left := fun f Z => natL k r f Z
    μIso_hom_natural_right := fun X f => natR k r X f
    associativity := association k l r e hl hr h
    left_unitality := unit_left k r e hr
    right_unitality := unit_right k l r e hl hr h }⟩

include e in
/-- A family of left and right translation isomorphisms on simple
generators with commuting mixed squares induces a strong tensor structure.
The comparison functor need not initially preserve tensor products. -/
theorem monoidal {ι : Type*} (G : ι → C) (J : ι → D) (gen : Generates k G)
    (l₀ : ∀ c, L F (G c) (J c)) (r₀ : ∀ c, R F (G c) (J c))
    (cross : ∀ c d, Cross (l₀ c) (r₀ d)) : Nonempty F.Monoidal := by
  have ll : ∀ i : SimpleClass C, ∃ U, ∃ m : L F i.rep U, ∀ d, Cross m (r₀ d) := by
    apply gen (fun X => ∃ U, ∃ m : L F X U, ∀ d, Cross m (r₀ d))
    · exact ⟨_,L.one F,fun _ => Cross.oneLeft _⟩
    · exact fun c => ⟨_,l₀ c,cross c⟩
    · rintro A B ⟨U,m,p⟩ ⟨V,n,q⟩
      exact ⟨_,m.mul n,fun d => (p d).mulLeft (q d)⟩
    · rintro A B ⟨U,m,p⟩ a
      exact ⟨_,m.change a (Iso.refl U),fun d => (p d).changeLeft _ _⟩
  choose U m p using ll
  have rr : ∀ j : SimpleClass C, ∃ V, ∃ n : R F j.rep V, ∀ i, Cross (m i) n := by
    apply gen (fun Z => ∃ V, ∃ n : R F Z V, ∀ i, Cross (m i) n)
    · exact ⟨_,R.one F,fun _ => Cross.oneRight _⟩
    · exact fun d => ⟨_,r₀ d,fun i => p i d⟩
    · rintro A B ⟨S,a,x⟩ ⟨T,b,y⟩
      exact ⟨_,a.mul b,fun i => (x i).mulRight (y i)⟩
    · rintro A B ⟨V,n,q⟩ b
      exact ⟨_,n.change b (Iso.refl V),fun i => (q i).changeRight _ _⟩
  choose V n q using rr
  exact of_simples k (fun i => (m i).normal e) (fun j => (n j).normal e) e
    (fun i => (m i).normal_norm e) (fun j => (n j).normal_norm e)
    (fun i j => ((q j i).changeLeft _ _).changeRight _ _)

end CatLib.GeneratorInterchange
