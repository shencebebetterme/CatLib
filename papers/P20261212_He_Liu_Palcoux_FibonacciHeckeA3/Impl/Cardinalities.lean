/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Orbits

/-! # Counting the quotients in Theorem 1.1

We compute the size of every module-rank fiber, and then use the
equality criterion on duals to give a bijection with the seven rows.
These conclusions concern actual module equivalence classes and
linear tensor equivalence classes of fusion categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory Actions SemisimpleModuleModel
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

def Row.count : Row → ℕ
  | .r2 | .r4 | .r8 | .r16 => 2
  | .r10 | .r12 | .r24 => 1

def Actions.Model.count : Model → ℕ
  | .r2 | .r4 => 2
  | .r6 => 0
  | _ => 1

theorem Row.moduleRank_injective : Function.Injective Row.moduleRank := by
  intro a b
  cases a <;> cases b <;> decide

universe u
variable {C : Type u} [Category.{0} C] [FusionCategory ℂ C]
    (H : HeckeRules C) (h : HeckeCenter C)

abbrev RankFiber (C : Type u) [Category.{0} C] [FusionCategory ℂ C] (n : ℕ) :=
  {x : ModuleClass C // moduleClassRank x = n}

namespace HeckeRules

/-- Split by labeled action, retaining the rank constraint. -/
def splitRank (n : ℕ) :
    RankFiber C n ≃ Σ r : Model, {_x : H.Fiber r // r.rank = n} where
  toFun x := ⟨H.actionRow x.val, ⟨⟨x.val,rfl⟩, (H.actionRow_rank x.val).trans x.property⟩⟩
  invFun x := ⟨x.2.val.val, (H.actionRow_rank x.2.val.val).symm.trans
    ((congrArg Model.rank x.2.val.property).trans x.2.property)⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨r,⟨⟨x,hx⟩,p⟩⟩
    subst r
    rfl

theorem rank_count (counts : ∀ r, Nat.card (H.Fiber r) = r.count) (r : Row) :
    Nat.card (RankFiber C r.moduleRank) = r.count := by
  let : Finite (ModuleClass C) := finite_classes ℂ C
  let := Fintype.ofEquiv _ rowOrder
  have part (s : Model) :
      Nat.card {_x : H.Fiber s // s.rank = r.moduleRank} =
        if s.rank = r.moduleRank then s.count else 0 := by
    by_cases eq : s.rank = r.moduleRank <;> simp [eq, counts]
  rw [Nat.card_congr (H.splitRank _), Nat.card_sigma]
  simp_rw [part]
  rw [← rowOrder.sum_comp]
  clear part
  revert r
  decide +kernel

end HeckeRules

namespace HeckeCenter

variable {M N : SemisimpleModuleModel.{u} ℂ C}
    (F : C ⥤ C) [F.Monoidal] [F.IsEquivalence] [F.Linear ℂ] [F.Additive]
    (swap : H.Reverses F) (hm : H.Lifts M .r2)
    (ne : moduleClass M ≠ moduleClass (M.restrict F)) (cells : X5Presentations M)
    (hn : H.Lifts N .r4) (ten : Model.r10.HasLift H.e)
include h swap hm ne cells hn ten

theorem action_counts (r : Model) : Nat.card (H.Fiber r) = r.count := by
  have two := (H.nonempty_fiber_iff _).mp
    ⟨⟨moduleClass M,(H.actionRow_iff M _).mpr hm⟩⟩
  cases r with
  | r2 => exact h.count_two H F swap hm ne
  | r4 => exact h.count_four_of_lift H F swap hm ne cells hn
  | r6 => let := h.no_six H; change Nat.card (H.Fiber .r6) = 0; simp
  | r8 | r8' => exact h.count_eight H two _ rfl
  | r10 | r12 | r16 | r16' | r24 => exact H.count_large_of_ten ten _ (by decide)

theorem eleven : Nat.card (ModuleClass C) = 11 := by
  rw [H.count_modules]
  simp_rw [h.action_counts H F swap hm ne cells hn ten]
  rfl

theorem table_counts (r : Row) : Nat.card (RankFiber C r.moduleRank) = r.count :=
  H.rank_count (h.action_counts H F swap hm ne cells hn ten) r

omit hn ten in
/-- Once every row occurs, tensor equivalence classes of Morita partners
are indexed by module rank. -/
theorem dual_bijection (all : ∀ r : Row, Nonempty (RankFiber C r.moduleRank)) :
    ∃ e : Row ≃ ↥(moritaClass ℂ C), ∀ r x,
      (e r).val = dualClass ℂ C x ↔ r.moduleRank = moduleClassRank x := by
  let p (r) := Classical.choice (all r)
  let f : Row → ↥(moritaClass ℂ C) := fun r =>
    ⟨dualClass ℂ C (p r).val, by rw [← range_dualClass]; exact ⟨_,rfl⟩⟩
  have iff (r : Row) (x : ModuleClass C) :
      (f r).val = dualClass ℂ C x ↔ r.moduleRank = moduleClassRank x := by
    change dualClass ℂ C (p r).val = _ ↔ _
    rw [h.dual_iff_rank H F swap hm ne cells, (p r).property]
  have inj : Function.Injective f := by
    intro r s eq
    exact Row.moduleRank_injective (((iff r (p s).val).mp (congrArg Subtype.val eq)).trans
      (p s).property)
  have sur : Function.Surjective f := by
    rintro ⟨y,hy⟩
    rw [← range_dualClass] at hy
    obtain ⟨x,rfl⟩ := hy
    induction x using Quotient.inductionOn with
    | _ P =>
      obtain ⟨r,⟨size,_⟩,_⟩ := h.ranks H P.comparison (exactAction P)
      exact ⟨r,Subtype.ext ((iff r (moduleClass P)).mpr size)⟩
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩,iff⟩

theorem seven : Nat.card (moritaClass ℂ C) = 7 := by
  have all (r : Row) : Nonempty (RankFiber C r.moduleRank) := by
    apply (Nat.card_pos_iff.mp _).1
    rw [h.table_counts H F swap hm ne cells hn ten]
    cases r <;> decide
  obtain ⟨e,_⟩ := h.dual_bijection H F swap hm ne cells all
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card]
  decide

end HeckeCenter
end CatLib.MoritaClassification
