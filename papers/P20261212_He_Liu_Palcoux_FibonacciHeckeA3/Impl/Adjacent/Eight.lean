/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.EightGram
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.Sixteen
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.FixedVectors
public import CatLib.TensorCategory.Module.FiniteFunctorCategory

/-! # Rank-eight uniqueness from the center overlap

The rank of the module functor category supplies the number of columns
in the mixed Gram matrix. Dominance follows from the underlying objects
of the simple left modules. The integral norm calculation then produces
an action on the root simple, which identifies the two lifts.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Actions.Model
open CategoryTheory MonoidalCategory MonoidalLeftAction ModuleInternalHom Limits
open scoped Classical MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

universe v
variable {C : Type*} [Category.{v} C] [FusionCategory ℂ C]
    (e : Fin 24 ≃ SimpleClass C) (unit : e 0 = fusionUnitClass ℂ)
    (sd : ∀ c, ((e (generator c)).rep)ᘁ ≅ (e (generator c)).rep)
    (fusion : ∀ v c j, categoryTable ℂ e v (generator c) j = rank24.N c v j)

section Action
variable {N : Type*} [Category.{v} N] [Abelian N] [Linear ℂ N]
    [MonoidalLeftAction C N] [LinearModuleCategory C N ℂ] [Fintype (SimpleClass N)]
    [FiniteAbelianCategory ℂ N] (sn : ∀ y : N, IsFiniteSemisimple y)
    (inn : IsIndecomposableSemisimpleAction (C := C) (M := N))

include sn in
private theorem root_action_eight (r : Model) (rank : r.rank = 8)
    (g : Fin r.rank ≃ SimpleClass N)
    (A : Mon C) (sep : IsSeparableAlgebraObject A.X)
    (gram : ∀ i j, moduleActionMatrix ℂ A.X (g i) (g j) = r.leftGram i j)
    (mixed : Nat.card (SimpleClass (LeftActionModules N A.X)) = 8) :
    Nonempty (ModObj A.X (g r.root).rep) := by
  let : PreservesFiniteColimits (actionLeft N A.X) := (actionLeft_exact A.X).2
  let := LeftActionModules.finiteAbelian ℂ A.X sep sn
  let := SimpleClass.fintype ℂ (LeftActionModules N A.X)
  obtain ⟨F, eq, obj⟩ := left_gram_factor sn g A sep
  have pos (i j) : 0 ≤ F i j := by rw [obj]; exact Int.natCast_nonneg _
  have dom (j) : ∃ i, F i j ≠ 0 := by
    by_contra! z
    have zero (a : SimpleClass N) : Module.finrank ℂ (a.rep ⟶ j.rep.A) = 0 := by
      obtain ⟨i, rfl⟩ := g.surjective a
      exact Nat.cast_eq_zero (R := ℤ) |>.mp ((obj i j).symm.trans (z i))
    have u : 𝟙 j.rep.A ≠ 0 := fun h => id_nonzero j.rep (Monad.Algebra.Hom.ext h)
    have p := Module.finrank_pos_iff_exists_ne_zero (R := ℂ) (M := j.rep.A ⟶ j.rep.A)
    have d := (sn j.rep.A).finrank_map_sum ℂ (𝟭 _) j.rep.A
    simp only [Functor.id_obj, zero, zero_mul, Finset.sum_const_zero] at d
    exact (p.mpr ⟨_, u⟩).ne' d
  rw [Nat.card_eq_fintype_card] at mixed
  obtain ⟨j, hj⟩ := r.root_column_eight rank mixed F pos
    (by ext i j; exact (eq i j).trans (gram i j)) dom
  have mult (i : SimpleClass N) : Module.finrank ℂ (i.rep ⟶ j.rep.A) =
      Module.finrank ℂ (i.rep ⟶ (g r.root).rep) := by
    obtain ⟨a, rfl⟩ := g.surjective i
    apply Nat.cast_injective (R := ℤ)
    rw [← obj, hj, simpleClass_hom_finrank]
    simp
  let u := (sn j.rep.A).isoOfHomDimensions ℂ (sn _) mult
  let := LeftActionModules.action j.rep
  let : IsMonHom (Iso.refl A.X).hom := inferInstanceAs (IsMonHom (𝟙 A.X))
  exact ⟨ModObj.ofIso (Iso.refl A.X) u⟩

include unit sd fusion sn inn in
/-- The mixed rank determines the algebra at the root of a rank-eight lift. -/
theorem internal_end_eight (r : Model) (rank : r.rank = 8)
    (g : Fin r.rank ≃ SimpleClass N)
    (hg : ∀ c i j, moduleActionMatrix ℂ (e (generator c)).rep (g i) (g j) =
      (r.triple.N c i j : ℤ)) (A : Mon C) (sep : IsSeparableAlgebraObject A.X)
    (obj : GoldenRatio.HasMultiplicities e r.profile A.X)
    (mixed : Nat.card (SimpleClass (LeftActionModules N A.X)) = 8) :
    Nonempty (A ≅ fusionEnd (C := C) ℂ (g r.root).rep) := by
  let u : (e 0).rep ≅ 𝟙_ C :=
    eqToIso (congrArg SimpleClass.rep unit) ≪≫ fusionUnitClassRepIso ℂ
  let n := g r.root
  have conn : Module.finrank ℂ (𝟙_ C ⟶ A.X) = 1 :=
    (Linear.homCongr ℂ u.symm (Iso.refl _)).finrank_eq.trans ((obj 0).trans r.profile_unit)
  have diag := (r.diagonal_iff_action ℂ e u sd fusion sn inn n).mpr ⟨g, rfl, hg⟩
  let h := fusionWitness (C := C) ℂ n.rep n.rep
  obtain ⟨t⟩ := internal_end_iso e sn n h A.X (fun i => (diag i).trans (obj i).symm)
  obtain ⟨a⟩ := root_action_eight sn r rank g A sep (r.leftGram_of_action e unit fusion sn g hg _ obj)
    mixed
  exact internal_end_iso_of_action A sep conn h t.symm

end Action

variable {M N : Type*}
    [Category.{v} M] [Abelian M] [Linear ℂ M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M ℂ] [Fintype (SimpleClass M)]
    [Category.{v} N] [Abelian N] [Linear ℂ N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N ℂ] [Fintype (SimpleClass N)]
    (sm : ∀ x : M, IsFiniteSemisimple x) (sn : ∀ y : N, IsFiniteSemisimple y)
    (im : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (inn : IsIndecomposableSemisimpleAction (C := C) (M := N))

include unit sd fusion sm sn im inn

/-- If the category of module functors between rank-eight lifts of the
same action has eight simples, the two lifts are equivalent. -/
theorem unique_of_rank_eight (r : Model) (rank : r.rank = 8)
    (f : Fin r.rank ≃ SimpleClass M)
    (hf : ∀ c i j, moduleActionMatrix ℂ (e (generator c)).rep (f i) (f j) =
      (r.triple.N c i j : ℤ))
    (g : Fin r.rank ≃ SimpleClass N)
    (hg : ∀ c i j, moduleActionMatrix ℂ (e (generator c)).rep (g i) (g j) =
      (r.triple.N c i j : ℤ))
    (mixed : Nat.card (SimpleClass (RightExactModuleFunctor C M N ℂ)) = 8) :
    Nonempty (ModuleEquivalence C M N) := by
  obtain ⟨A, sa, _, oa, E, lin⟩ := r.presentation_of_lift e unit sd fusion sm im f hf
  obtain ⟨B, sb, conn, ob, D, lin'⟩ := r.presentation_of_lift e unit sd fusion sn inn g hg
  let := RightModules.finiteAbelian ℂ B
  let := SimpleClass.fintype ℂ (RightModules B.X)
  let u : (e 0).rep ≅ 𝟙_ C := eqToIso (congrArg SimpleClass.rep unit) ≪≫ fusionUnitClassRepIso ℂ
  let ss := RightModules.semisimple_of_fusion ℂ sb
  let irr := RightModules.indecomposable_of_separable_of_finrank_one ℂ B.X sb conn
  obtain ⟨p, hp⟩ := r.action_of_algebra ℂ e u sd fusion B sb ob
  let V := (ModuleFunctor.congrExact E D ℂ).trans (RightExactModuleFunctor.evaluate ℂ A B)
  have card := Nat.card_congr (SimpleClass.equivOfEquivalence V)
  obtain ⟨t⟩ := r.internal_end_eight e unit sd fusion ss irr rank p hp A sa oa (card.symm.trans mixed)
  let h (x : RightModules B.X) := fusionWitness (C := C) ℂ (p r.root).rep x
  let Q := reconstructionFromSimple ss irr (p r.root) h
  exact ⟨((E.trans (TwoCategory.rightModulesEquivalence t)).trans Q.inverse).trans D.inverse⟩

/-- Rank-eight uniqueness given the overlap identities of Proposition 2.1.
The two central vectors need only be normalized fixed vectors. -/
theorem unique_eight_of_overlap (r : Model) (rank : r.rank = 8)
    (f : Fin r.rank ≃ SimpleClass M)
    (hf : ∀ c i j, moduleActionMatrix ℂ (e (generator c)).rep (f i) (f j) =
      (r.triple.N c i j : ℤ))
    (g : Fin r.rank ≃ SimpleClass N)
    (hg : ∀ c i j, moduleActionMatrix ℂ (e (generator c)).rep (g i) (g j) =
      (r.triple.N c i j : ℤ))
    {a b : Fin 29 → ℕ} (ha : IsFixed a) (hb : IsFixed b)
    (ra : heckeRank a = Nat.card (SimpleClass M))
    (rb : heckeRank b = Nat.card (SimpleClass N))
    (mixed : Nat.card (SimpleClass (RightExactModuleFunctor C M N ℂ)) = overlap a b) :
    Nonempty (ModuleEquivalence C M N) := by
  have x : heckeRank a = 8 :=
    ra.trans ((Nat.card_congr f.symm).trans ((Nat.card_fin _).trans rank))
  have y : heckeRank b = 8 :=
    rb.trans ((Nat.card_congr g.symm).trans ((Nat.card_fin _).trans rank))
  have same := heckeRank_injective hb ha (y.trans x.symm)
  have eq := heckeRank_injective ha
    (show IsFixed (candidate 2 0) from candidate_fixed (by decide) (by decide))
    (x.trans (rank_table 3).1.symm)
  apply r.unique_of_rank_eight e unit sd fusion sm sn im inn rank f hf g hg
  rw [mixed, same, eq]
  exact (rank_table 3).2.1

end CatLib.MoritaClassification.Actions.Model
