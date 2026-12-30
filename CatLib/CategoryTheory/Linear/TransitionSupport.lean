/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:48:53 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.TransitionCoordinates
import Mathlib.Algebra.Module.Torsion.Field

/-! # Extracting matrices from split summands

Matrix entries are chosen zero outside admissible paths. Completeness
of the target makes the local composites with projections determine a
natural transformation on the chosen collection of objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.Transition
open CategoryTheory Category
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000

variable {I S T k : Type*} [Field k] [DecidableEq I]
    {a : Transition I S} {b : Transition I T}

/-- The support of an entry includes both admissibility conditions. -/
def Supported (a : Transition I S) (b : Transition I T) (m : Entries k I S T) : Prop :=
  ∀ i s t, m i s t ≠ 0 →
    a.valid i s = true ∧ b.valid i t = true ∧ a.target i s = b.target i t

namespace Frame
variable {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    {N : I → C} {F G : C ⥤ C}
    (P : Frame N F a) (Q : Frame N G b) [Fintype T] (f : F ⟶ G)

/-- An entry between labels is a scalar on the identity if they agree,
and zero otherwise. -/
def Scalar (k : Type*) [Field k] [Linear k C] (N : I → C)
    {i j : I} (u : N i ⟶ N j) : Prop :=
  if h : i = j then ∃ z : k, u = z • eqToHom (congrArg N h) else u = 0

theorem exists_entries (c : Q.Complete)
    (h : ∀ i s t, a.valid i s = true → b.valid i t = true →
      Scalar k N (P.inc i s ≫ f.app (N i) ≫ Q.ret i t)) :
    ∃ m : Entries k I S T, Supported a b m ∧ P.Represents Q f m := by
  have r : ∀ i s t, ∃ z : k, (z ≠ 0 →
      a.valid i s = true ∧ b.valid i t = true ∧ a.target i s = b.target i t) ∧
      P.inc i s ≫ f.app (N i) ≫ Q.ret i t ≫ Q.inc i t =
        z • Q.inclusion i (a.target i s) t := by
    intro i s t
    cases p : a.valid i s
    · exact ⟨0,by simp,by simp [(P.absent i s p).1]⟩
    cases q : b.valid i t
    · exact ⟨0,by simp,by simp [(Q.absent i t q).1]⟩
    have d := h i s t p q
    unfold Scalar at d
    split at d
    · rename_i e
      obtain ⟨z,hz⟩ := d
      exact ⟨z,fun _ => ⟨rfl,rfl,e⟩,by
        rw [← assoc (f.app _),← assoc,hz,Linear.smul_comp,Frame.inclusion,dite_eq_left e]⟩
    exact ⟨0,by simp,by rw [← assoc (f.app _),← assoc,d,Limits.zero_comp,zero_smul]⟩
  choose m q u using r
  refine ⟨m,q,represents_of_target (fun i s t e => (q i s t e).2.2) ?_⟩
  intro i s
  simp_rw [← u,← Preadditive.comp_sum,c i,comp_id]

theorem absent_inclusion (i j : I) (s : S) (h : a.valid i s = false) :
    P.inclusion i j s = 0 := by
  unfold inclusion
  split
  · rw [(P.absent i s h).1,Limits.comp_zero]
  rfl

variable {P Q f}

theorem Represents.on_slot {m : Entries k I S T} (p : P.Represents Q f m)
    (i : I) (s : S) :
    P.inc i s ≫ f.app (N i) = ∑ t, m i s t • Q.inclusion i (a.target i s) t := by
  rw [← inclusion_self P i s,p]

/-- Reading a column given by one of the basis inclusions. -/
theorem Represents.single [DecidableEq T] {m : Entries k I S T} (p : P.Represents Q f m)
    (z : ∀ i, 𝟙 (N i) ≠ 0) (supp : Supported a b m) (i : I) (s : S) (t : T)
    (e : a.target i s = b.target i t) (v : b.valid i t = true)
    (r : P.inclusion i (b.target i t) s ≫ f.app (N i) = Q.inc i t)
    (u : T) : m i s u = if t = u then 1 else 0 := by
  have h : ∀ j, P.inclusion i j s ≫ f.app (N i) = Q.inclusion i j t := by
    intro j
    by_cases d : j = b.target i t
    · subst j
      rw [r,inclusion_self]
    rw [P.inclusion_zero _ _ _ (fun x => d (x.trans e)), Q.inclusion_zero _ _ _ d,
      Limits.zero_comp]
  by_cases d : b.valid i u = true
  · apply smul_left_injective k (z (b.target i u))
    dsimp only
    rw [← p.read i s u d,← assoc,h]
    split
    · subst u
      rw [inclusion_self,Q.exact _ _ v,one_smul]
    rename_i g
    rw [inclusion_ret Q _ _ g,zero_smul]
  rw [ite_eq_right (show t ≠ u from by rintro rfl; contradiction)]
  by_contra n
  exact d (supp _ _ _ n).2.1

end Frame
end CatLib.Transition
