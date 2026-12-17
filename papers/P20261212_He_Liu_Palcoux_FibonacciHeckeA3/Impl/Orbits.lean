/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.FourExchange
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.Blocks

/-! # Identifying the tensor classes of the duals

Module rank detects tensor equivalence of the duals. The two exceptional
even parts are identified using the characterization by noncommutativity
and rank seven, without choosing an equivalence between flat connections.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory Actions SemisimpleModuleModel
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

universe u
variable {C : Type u} [Category.{0} C] [FusionCategory ℂ C]
    (H : HeckeRules C) (h : HeckeCenter C) {M : SemisimpleModuleModel.{u} ℂ C}
    (F : C ⥤ C) [F.Monoidal] [F.IsEquivalence] [F.Linear ℂ] [F.Additive]
    (swap : H.Reverses F) (hm : H.Lifts M .r2)
    (ne : moduleClass M ≠ moduleClass (M.restrict F))

namespace HeckeCenter
include h swap hm ne

theorem rank_two_dual {x : ModuleClass C} (two : moduleClassRank x = 2) :
    dualClass ℂ C x = dualClass ℂ C (moduleClass M) := by
  have r : H.actionRow x = .r2 := by
    rw [← H.actionRow_rank] at two
    revert two
    cases H.actionRow x <;> decide
  rcases h.two_orbit H F swap hm ne x r with rfl | rfl
  · rfl
  · exact dualClass_restrict ℂ C F (moduleClass M)

/-- In the whole Morita class there is only one tensor class with a
noncommutative Grothendieck ring and seven simples. -/
theorem exceptional_class (B : FusionModel.{u,0,0} ℂ)
    (b : AreCategoricallyMoritaEquivalent.{u,0} ℂ C B.carrier)
    (seven : Nat.card (SimpleClass B.carrier) = 7)
    (nc : ∃ a c : GrothendieckRing B.carrier, a * c ≠ c * a) :
    B.tensorClass = dualClass ℂ C (moduleClass M) := by
  obtain ⟨N,cat,ab,lin,act,lm,ex,⟨t⟩⟩ := b
  let : Projective (𝟙_ C) := FusionCategory.projective ℂ _
  let ss := ex.semisimple ℂ
  let P : SemisimpleModuleModel.{u} ℂ C := ⟨N,ss,t.nonempty_simples ss,t.indecomposable ss⟩
  rw [← P.dualClass_eq (D := B) t]
  apply h.rank_two_dual H F swap hm ne
  exact (h.along_rank H t ex).symm.trans
    ((h.along t ex).rank_two_iff_noncommutative_seven.mpr ⟨seven,nc⟩)

variable (cells : X5Presentations M)
include cells

theorem dual_of_same_row (r : Model) (x y : H.Fiber r) :
    dualClass ℂ C x.val = dualClass ℂ C y.val := by
  have unique (u : Subsingleton (H.Fiber r)) : dualClass ℂ C x.val = dualClass ℂ C y.val :=
    congrArg (fun z : H.Fiber r => dualClass ℂ C z.val) (u.elim x y)
  cases r with
  | r2 =>
    exact (h.rank_two_dual H F swap hm ne (x := x.val)
      (by rw [← H.actionRow_rank,x.property]; rfl)).trans
      (h.rank_two_dual H F swap hm ne (x := y.val)
        (by rw [← H.actionRow_rank,y.property]; rfl)).symm
  | r4 =>
    clear unique
    obtain ⟨x,hx⟩ := x
    obtain ⟨y,hy⟩ := y
    induction x, y using Quotient.inductionOn₂ with
    | _ P Q =>
      rcases h.four_orbit H F swap hm ne cells ((H.actionRow_iff P _).mp hx)
        ((H.actionRow_iff Q _).mp hy) with eq | eq
      · exact congrArg (dualClass ℂ C) eq.symm
      · exact (dualClass_restrict ℂ C F (moduleClass P)).symm.trans
          (congrArg (dualClass ℂ C) eq.symm)
  | r6 => exact (h.no_six H).false x |>.elim
  | r8 | r8' => exact unique (h.unique_eight H _ rfl)
  | r10 => exact unique H.unique_ten
  | r12 => exact unique H.unique_twelve
  | r16 | r16' => exact unique (H.unique_sixteen _ rfl)
  | r24 => exact unique H.unique_regular

/-- Equality in the quotient by linear tensor equivalences. -/
theorem dual_iff_rank (x y : ModuleClass C) :
    dualClass ℂ C x = dualClass ℂ C y ↔ moduleClassRank x = moduleClassRank y := by
  refine ⟨h.rank_of_same_dual H, fun eq => ?_⟩
  rw [← H.actionRow_rank, ← H.actionRow_rank] at eq
  have alt : ∀ a b : Model, a.rank = b.rank → a = b ∨ a.flip = b := by
    intro a b
    cases a <;> cases b <;> decide
  rcases alt _ _ eq with r | r
  · exact h.dual_of_same_row H F swap hm ne cells _ ⟨x,r⟩ ⟨y,rfl⟩
  · exact (dualClass_restrict ℂ C F x).symm.trans
      (h.dual_of_same_row H F swap hm ne cells _
        ⟨restrictPerm ℂ F x,(H.actionRow_restrict F swap x).trans r⟩ ⟨y,rfl⟩)

end HeckeCenter
end CatLib.MoritaClassification
