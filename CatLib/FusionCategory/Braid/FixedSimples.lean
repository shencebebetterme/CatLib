/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:15:11 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SimpleComponents
public import CatLib.CategoryTheory.Abelian.SimpleEquivalence
public import CatLib.FusionCategory.Braid.GeneratorComparison
public import CatLib.TensorCategory.Functor.Equivalence.Laws
public import CatLib.TensorCategory.SelfBraidingTraceSum

/-! # Fixed simple classes and braidings on a tensor generator

For a generator whose square is multiplicity-free, every crossing on
that square is determined by the traces on its one-dimensional fusion
spaces. A braided equivalence fixing the simple labels preserves all
these traces. Thus on a fixed tensor product such an equivalence between
two braidings forces literal equality of the braidings.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory TensorCategory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]

/-- A self-crossing acts by its trace on each fusion channel of multiplicity at most one. -/
theorem comp_selfBraiding_eq_trace [BraidedCategory C] {S X : C}
    (one : Module.finrank k (S ⟶ X ⊗ X) ≤ 1) (g : S ⟶ X ⊗ X) :
    g ≫ (β_ X X).hom = selfBraidingTrace k S X • g := by
  by_cases e : g = 0
  · simp [e]
  have line := (finrank_eq_one_iff_of_nonzero' g e).mp
    (one.antisymm (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨g,e⟩))
  have span (u) : ∃ a : k, u = a • g := (line u).imp fun _ t => t.symm
  obtain ⟨r,h⟩ := span (g ≫ (β_ X X).hom)
  rw [selfBraidingTrace_of_comp_braiding_eq_smul k e span h,h]

/-- For a generator with multiplicity-free square the traces on its
self-fusion spaces distinguish braidings on a given tensor product. -/
theorem braiding_ext_of_selfBraidingTrace {X : C}
    (cover : ∀ i : SimpleClass C, ∃ n, Nonempty (Retract i.rep (ActionLink.level X n)))
    (free : ∀ i : SimpleClass C, Module.finrank k (i.rep ⟶ X ⊗ X) ≤ 1)
    (b c : BraidedCategory C)
    (eq : ∀ i : SimpleClass C,
      @selfBraidingTrace k _ C _ _ _ _ b i.rep X = @selfBraidingTrace k _ C _ _ _ _ c i.rep X) :
    b = c := by
  apply braiding_ext_of_levels (k := k) cover
  apply FusionCenter.hom_ext_from_simple k
  intro i g
  rw [@comp_selfBraiding_eq_trace k _ C _ _ b _ _ (free i) g,
      @comp_selfBraiding_eq_trace k _ C _ _ c _ _ (free i) g,eq i]

/-- A braiding is rigid under tensor equivalences fixing all simple
classes if one simple tensor generator has multiplicity-free square. -/
theorem braiding_eq_of_fixed_simples (x : SimpleClass C)
    (cover : ∀ i : SimpleClass C, ∃ n, Nonempty (Retract i.rep (ActionLink.level x.rep n)))
    (free : ∀ i : SimpleClass C, Module.finrank k (i.rep ⟶ x.rep ⊗ x.rep) ≤ 1)
    (fixed : ∀ (E : C ≌ C) [E.functor.Additive] [E.functor.Linear k] [E.functor.Monoidal],
      ∀ i, SimpleClass.mapEquivalence E.functor i = i)
    (b c : BraidedCategory C) (eq : @IsBraidedEquivalent k _ C _ _ _ _ C _ _ _ _ b c) : b = c := by
  obtain ⟨E,m,a,l⟩ := (@isBraidedEquivalent_iff k _ C _ _ _ _ C _ _ _ _ b c).mp eq
  let := m.toMonoidal
  let j (i : SimpleClass C) : E.functor.obj i.rep ≅ i.rep :=
    (SimpleClass.mapRepIso E.functor i).symm ≪≫ eqToIso (congrArg SimpleClass.rep (fixed E i))
  apply braiding_ext_of_selfBraidingTrace k cover free
  intro i
  exact (@selfBraidingTrace_map k _ C _ _ _ _ b C _ _ _ _ c E.functor m a l _ _ i.rep x.rep).symm.trans
    (@selfBraidingTrace_congr k _ C _ _ _ _ c _ _ _ _ (j i) (j x))

end CatLib
