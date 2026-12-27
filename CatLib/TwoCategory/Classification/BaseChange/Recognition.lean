/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Recognition
/-
A criterion for linear 2-categories to be finite semisimple.
-/
public import CatLib.CategoryTheory.Bicategory.HomModule.Linear
public import CatLib.TwoCategory.Classification.BaseChange.Sums
public import CatLib.CategoryTheory.Semisimple.NaturalRetract
public import CatLib.TwoCategory.FiniteSemisimpleTransfer
public import CatLib.TwoCategory.Suspension.ModFiniteSemisimple

@[expose] public section
open CatLib
/-!
# Recognition of finite semisimple 2-categories

Let every object of a linear 2-category be a retract of one object `a`, let the category of
1-endomorphisms of `a` be finite semisimple with adjoints, and let idempotent 2-morphisms and the
separable monads on `a` split.  Then the 2-category is that of the finite semisimple module
categories of the multifusion category of 1-endomorphisms, so it is finite semisimple.

## Main results

* `CatLib.HigherCategory.MultifusionClassification.isFiniteSemisimpleTwoCategory_of_retracts`: the
  criterion.
-/

universe w w' v u

open CategoryTheory Bicategory Limits

namespace CatLib.HigherCategory.MultifusionClassification

variable {k : Type w} [Field k] {B : Type u} [Bicategory.{w', v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [LocallyFiniteLinear k B] {a b : B}

/-- The 1-morphisms between retracts of two objects form a finite semisimple category if those
between the objects do and idempotents split. -/
theorem isFiniteSemisimple_hom_of_retracts {a a' b b' : B}
    (h : Linear.IsFiniteSemisimple k (a ⟶ a')) [IsIdempotentComplete (b ⟶ b')] {l : b ⟶ a}
    {r : a ⟶ b} (t : Retract (𝟙 b) (l ≫ r)) {l' : b' ⟶ a'} {r' : a' ⟶ b'}
    (t' : Retract (𝟙 b') (l' ≫ r')) : Linear.IsFiniteSemisimple k (b ⟶ b') := by
  have hpost {c d e : B} (f : d ⟶ e) : (postcomp c f).Additive ∧ (postcomp c f).Linear k :=
    ⟨⟨fun {_ _ _ _} => CatLib.TwoCategory.LocallyAdditive.add_whiskerRight _ _ f⟩,
      ⟨fun _ _ => CatLib.TwoCategory.LocallyLinear.smul_whiskerRight _ _ f⟩⟩
  have hpre {c d e : B} (f : d ⟶ e) : (precomp c f).Additive ∧ (precomp c f).Linear k :=
    ⟨⟨fun {_ _ _ _} => CatLib.TwoCategory.LocallyAdditive.whiskerLeft_add f _ _⟩,
      ⟨fun _ _ => CatLib.TwoCategory.LocallyLinear.whiskerLeft_smul f _ _⟩⟩
  let F := precomp b' r ⋙ postcomp a l'
  let G := precomp a' l ⋙ postcomp b r'
  obtain ⟨_, _⟩ := hpost (c := a) l'
  obtain ⟨_, _⟩ := hpost (c := b) r'
  obtain ⟨_, _⟩ := hpre (c := b') r
  obtain ⟨_, _⟩ := hpre (c := a') l
  have : F.Additive := inferInstance
  have : F.Linear k := inferInstance
  have : G.Additive := inferInstance
  let i : 𝟭 (b ⟶ b') ⟶ F ⋙ G :=
    { app := fun g => 𝟙 g ⊗≫ t.i ▷ g ⊗≫ l ◁ r ◁ g ◁ t'.i ⊗≫ 𝟙 ((l ≫ (r ≫ g) ≫ l') ≫ r')
      naturality := fun g g' θ => by
        calc θ ≫ (𝟙 g' ⊗≫ t.i ▷ g' ⊗≫ l ◁ r ◁ g' ◁ t'.i ⊗≫ 𝟙 ((l ≫ (r ≫ g') ≫ l') ≫ r'))
            = 𝟙 g ⊗≫ (𝟙 b ◁ θ ≫ t.i ▷ g') ⊗≫ l ◁ r ◁ g' ◁ t'.i ⊗≫
                𝟙 ((l ≫ (r ≫ g') ≫ l') ≫ r') := by bicategory
          _ = 𝟙 g ⊗≫ t.i ▷ g ⊗≫ l ◁ r ◁ (θ ▷ 𝟙 b' ≫ g' ◁ t'.i) ⊗≫
                𝟙 ((l ≫ (r ≫ g') ≫ l') ≫ r') := by rw [whisker_exchange]; bicategory
          _ = (𝟙 g ⊗≫ t.i ▷ g ⊗≫ l ◁ r ◁ g ◁ t'.i ⊗≫ 𝟙 ((l ≫ (r ≫ g) ≫ l') ≫ r')) ≫
                (l ◁ ((r ◁ θ) ▷ l')) ▷ r' := by rw [← whisker_exchange]; bicategory }
  let p : F ⋙ G ⟶ 𝟭 (b ⟶ b') :=
    { app := fun g => 𝟙 ((l ≫ (r ≫ g) ≫ l') ≫ r') ⊗≫ l ◁ r ◁ g ◁ t'.r ⊗≫ t.r ▷ g ⊗≫ 𝟙 g
      naturality := fun g g' θ => by
        calc (l ◁ ((r ◁ θ) ▷ l')) ▷ r' ≫
              (𝟙 ((l ≫ (r ≫ g') ≫ l') ≫ r') ⊗≫ l ◁ r ◁ g' ◁ t'.r ⊗≫ t.r ▷ g' ⊗≫ 𝟙 g')
            = 𝟙 ((l ≫ (r ≫ g) ≫ l') ≫ r') ⊗≫ l ◁ r ◁ (θ ▷ (l' ≫ r') ≫ g' ◁ t'.r) ⊗≫
                t.r ▷ g' ⊗≫ 𝟙 g' := by bicategory
          _ = 𝟙 ((l ≫ (r ≫ g) ≫ l') ≫ r') ⊗≫ l ◁ r ◁ g ◁ t'.r ⊗≫
                ((l ≫ r) ◁ θ ≫ t.r ▷ g') ⊗≫ 𝟙 g' := by rw [← whisker_exchange]; bicategory
          _ = _ := by rw [whisker_exchange]; bicategory }
  have hip (g : b ⟶ b') : i.app g ≫ p.app g = 𝟙 g := by
    calc (𝟙 g ⊗≫ t.i ▷ g ⊗≫ l ◁ r ◁ g ◁ t'.i ⊗≫ 𝟙 ((l ≫ (r ≫ g) ≫ l') ≫ r')) ≫
          (𝟙 ((l ≫ (r ≫ g) ≫ l') ≫ r') ⊗≫ l ◁ r ◁ g ◁ t'.r ⊗≫ t.r ▷ g ⊗≫ 𝟙 g)
        = 𝟙 g ⊗≫ t.i ▷ g ⊗≫ l ◁ r ◁ g ◁ (t'.i ≫ t'.r) ⊗≫ t.r ▷ g ⊗≫ 𝟙 g := by bicategory
      _ = 𝟙 g ⊗≫ (t.i ≫ t.r) ▷ g ⊗≫ 𝟙 g := by rw [t'.retract]; bicategory
      _ = 𝟙 g := by rw [t.retract]; bicategory
  have := h.1
  have : HasFiniteBiproducts (b ⟶ b') := hasFiniteBiproducts_of_orthogonal fun n f => by
    let g j := F.obj (f j)
    refine ⟨G.obj (⨁ g), fun j => i.app (f j) ≫ G.map (biproduct.ι g j),
      fun j => G.map (biproduct.π g j) ≫ p.app (f j), fun j => ?_, fun j j' hj => ?_⟩
    · rw [Category.assoc, ← Functor.map_comp_assoc, biproduct.ι_π_self,
        CategoryTheory.Functor.map_id]
      exact (congrArg _ (Category.id_comp _)).trans (hip _)
    · rw [Category.assoc, ← Functor.map_comp_assoc, biproduct.ι_π_ne _ hj, Functor.map_zero,
        zero_comp, comp_zero]
  exact h.of_naturalRetract _ _ i p (NatTrans.ext (funext hip))

/-- The 1-endomorphisms of an object form a multifusion category if they are finite semisimple and
have adjoints. -/
theorem isMultifusion_endCat (h : Linear.IsFiniteSemisimple k (a ⟶ a))
    (h' : ∀ f : a ⟶ a, HasBothAdjoints f) : CatLib.AdmitsMultifusion k (EndCat a) :=
  have h₁ := HomCat.isFiniteAbelian h
  have h₂ := HomCat.isSemisimple h
  have h₃ : AdmitsLocallyFinite k (EndCat a) := inferInstance
  (h₃.multitensor (EndCat.nonempty_rigidCategory h') (EndCat.monoidalPreadditive k)
    (EndCat.monoidalLinear k)).multifusion
    (AdmitsFiniteAbelian.finite_simples (k := k) (C := HomCat a a)) h₂

variable [IsAlgClosed k] [CharZero k]

/-- **A criterion for finite semisimple 2-categories.**  A linear 2-category in which idempotent
2-morphisms split is finite semisimple if every object is a retract of an object `a` whose category
of 1-endomorphisms is finite semisimple with adjoints and on which separable monads split. -/
theorem isFiniteSemisimpleTwoCategory_of_retracts (a : B)
    (h₁ : Linear.IsFiniteSemisimple k (a ⟶ a)) (h₂ : ∀ f : a ⟶ a, HasBothAdjoints f)
    (h₃ : ∀ b c : B, IsIdempotentComplete (b ⟶ c))
    (h₄ : SeparableMonadsSplitAt a)
    (h₅ : ∀ b : B, ∃ (l : b ⟶ a) (r : a ⟶ b), Nonempty (Retract (𝟙 b) (l ≫ r))) :
    IsFiniteSemisimpleTwoCategory B k := by
  have h (b : B) : Linear.IsFiniteSemisimple k (a ⟶ b) :=
    let ⟨_, _, ⟨t⟩⟩ := h₅ b
    isFiniteSemisimple_hom_of_retracts h₁ (Retract.ofIso (λ_ (𝟙 a)).symm) t
  have := EndCat.monoidalPreadditive (a := a) k
  have := EndCat.monoidalLinear (a := a) k
  have := isMultifusion_endCat h₁ h₂
  have := SemisimpleModuleCat.locallyLinear.{w', max v w'} (k := k) (A := EndCat a)
  have hF := homModulePseudofunctor_isLinear k h
  have := hF.additive
  have := hF.linear
  exact CatLib.HigherCategory.MultifusionClassification.isFiniteSemisimpleTwoCategory_of_equivalence
    (homModulePseudofunctor k h)
    (fun b c =>
      let ⟨_, _, ⟨t⟩⟩ := h₅ b
      homModulePseudofunctor_mapFunctor_isEquivalence k h t.i t.r t.retract (h₃ b c))
    (IsFiniteSemisimpleTwoCategory.exists_homModule_equivalence h h₄)
    (SemisimpleModuleCat.isFiniteSemisimpleTwoCategory k (EndCat a))

end CatLib.HigherCategory.MultifusionClassification
