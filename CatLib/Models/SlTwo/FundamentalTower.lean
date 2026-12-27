/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:21:58 +08:00
-/
module

public import CatLib.Models.SlTwo.Walk
public import CatLib.Models.SlTwo.ModuleGraphs
public import CatLib.FusionCategory.Frobenius.ActionRecognition

/-! # The fundamental tower and recognition of SU(2) actions

The fusion graph of the line of weight one is the path along the
alcove. Its powers alternate parity and acquire at most one new
simple every two steps, with multiplicity one.
-/

@[expose] public section
namespace CatLib.SlTwo
open CategoryTheory MonoidalCategory ActionLink
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace RecouplingData
variable {k : ℕ} (D : RecouplingData k) (hk : 1 ≤ k)
local notation "X" => D.spinHalf hk

theorem spinHalf_support (n : ℕ) (i : Weight k) :
    (0 < Module.finrank ℂ ((D.labels i).rep ⟶ level X n) ↔ i.val ≤ n ∧ i.val % 2 = n % 2) ∧
    (i.val = n → Module.finrank ℂ ((D.labels i).rep ⟶ level X n) = 1) := by
  let : Fintype (SimpleClass D.Category) := Fintype.ofEquiv _ D.labels
  let b : Weight k := ⟨1,by omega⟩
  refine walk_count (table k b) (fun m l => l.val ≤ m ∧ l.val % 2 = m % 2)
    (fun m l => l.val = m) ?_ ?_ (fun h e => Fin.ext (h.trans e.symm))
    (fun m l => Module.finrank ℂ ((D.labels l).rep ⟶ level X m)) ?_ ?_
    (fun h => ⟨h.le,congrArg (· % 2) h⟩) n i
  · intro m j h
    by_cases z : j.val = 0
    · refine ⟨b,by unfold b; dsimp; omega,?_⟩
      rw [fundamental_rule hk]; simp [b,z]
    · refine ⟨⟨j.val-1,by omega⟩,by dsimp; omega,?_⟩
      rw [fundamental_rule hk]; dsimp; split_ifs <;> omega
  · intro m l j h r
    rw [fundamental_rule hk] at r
    split_ifs at r <;> omega
  · intro j
    let : Simple (𝟙_ D.Category) := FusionCategory.simpleUnit ℂ
    rw [level,finrank_hom_simple_simple ℂ,← SimpleClass.of_eq_iff,SimpleClass.of_rep]
    change (0 < (if D.labels j = D.labels 0 then 1 else 0) ↔ _) ∧
      (_ → (if D.labels j = D.labels 0 then 1 else 0) = 1)
    simp only [Equiv.apply_eq_iff_eq,Fin.ext_iff,Fin.val_zero]
    split <;> omega
  · intro m j
    change Module.finrank ℂ ((D.labels j).rep ⟶ (tensorLeft X).obj (level X m)) = _
    rw [hom_finrank_map_eq_sum_simples,← Equiv.sum_comp D.labels]
    refine Finset.sum_congr rfl fun l _ => congrArg (_ * ·) ?_
    exact (Linear.homCongr ℂ (SimpleClass.repOfIso (D.line j))
      ((tensorLeft X).mapIso (SimpleClass.repOfIso (D.line l)))).finrank_eq.trans
        (D.line_multiplicity b l j)

theorem spinHalf_oneNew (n : ℕ) : TensorLink.OneNew ℂ (level X (n+2)) (level X n) := by
  let i : Weight k := ⟨min k (n+2),by omega⟩
  refine ⟨D.labels i,fun j => ?_⟩
  obtain ⟨l,rfl⟩ := D.labels.surjective j
  rw [(D.spinHalf_support hk _ _).1,(D.spinHalf_support hk n _).1]
  intro h
  by_cases a : l.val ≤ n
  · exact Or.inl ⟨a,by omega⟩
  exact Or.inr ⟨congrArg D.labels (Fin.ext (by unfold i; dsimp; omega)),
    (D.spinHalf_support hk _ _).2 (by omega)⟩

theorem spinHalf_apart (n : ℕ) (f : level X n ⟶ level X (n+1)) : f = 0 := by
  apply Semisimple.map_ext_simple (𝟭 D.Category) (IsMultifusionCategory.semisimple (k:=ℂ) _)
  intro i g
  obtain ⟨j,rfl⟩ := D.labels.surjective i
  rw [Limits.comp_zero]
  change g ≫ f = 0
  by_contra nf
  have h := (D.spinHalf_support hk n j).1.mp
    (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨g,fun h => nf (by rw [h,Limits.zero_comp])⟩)
  have l := (D.spinHalf_support hk (n+1) j).1.mp
    (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨g ≫ f,nf⟩)
  omega

theorem spinHalf_cover (i : SimpleClass D.Category) : ∃ n, Nonempty (Retract i.rep (level X n)) := by
  obtain ⟨j,rfl⟩ := D.labels.surjective i
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    ((D.spinHalf_support hk j.val j).1.mpr ⟨le_rfl,rfl⟩)
  obtain ⟨g,hg⟩ := (IsMultifusionCategory.semisimple (k:=ℂ) _).simple_map_retract hf
  exact ⟨j.val,⟨⟨f,g,hg⟩⟩⟩

/-- Every vertex matching of two spin-half action graphs lifts to
a module equivalence, for any positive level. -/
theorem spinHalf_recognition {M N : Type*}
    [Category* M] [Abelian M] [Linear ℂ M] [FiniteAbelianCategory ℂ M]
    [Category* N] [Abelian N] [Linear ℂ N] [FiniteAbelianCategory ℂ N]
    [MonoidalLeftAction D.Category M] [MonoidalLeftAction D.Category N]
    [LinearModuleCategory D.Category M ℂ] [LinearModuleCategory D.Category N ℂ]
    [Nonempty (SimpleClass M)]
    (ss : ∀ x : M, IsFiniteSemisimple x) (tt : ∀ y : N, IsFiniteSemisimple y)
    (irr : IsIndecomposableSemisimpleAction (C:=D.Category) (M:=M))
    (jrr : IsIndecomposableSemisimpleAction (C:=D.Category) (M:=N))
    (e : SimpleClass M ≃ SimpleClass N)
    (adj : ∀ s u, moduleActionMatrix ℂ X (e u) (e s) = moduleActionMatrix ℂ X u s) :
    ∃ U : ModuleEquivalence D.Category M N, ∀ i : SimpleClass M, Nonempty (U.toFunctor.obj i.rep ≅ (e i).rep) := by
  let := D.spinHalfPairing hk
  exact module_equivalence_of_action_graph
    (fpDim_lt_two_of_coxeter (by omega) (D.spinHalf_dim hk)) (D.spinHalf_loop hk)
    (D.spinHalf_oneNew hk) (D.spinHalf_apart hk) (D.spinHalf_cover hk) ss tt irr jrr e adj

end RecouplingData
end CatLib.SlTwo
