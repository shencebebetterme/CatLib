/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:02:27 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.TransitionCoordinates
public import CatLib.CategoryTheory.Linear.ActionSchur

/-! # Comparison of two complete systems of transition frames

A chosen identification of the summands determines an isomorphism of
the split objects, including repeated copies of the same simple object.
For a family of Schur generators this extends to a natural intertwiner
between endofunctors. The comparison is compatible with composition of
transitions and respects maps with the same coordinates.
-/

@[expose] public section
noncomputable section
namespace CatLib.Transition.Frame
open CategoryTheory Category ActionComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {I S T : Type*} {a : Transition I S} {b : Transition I T}
    {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    {N : I → C} {M : I → D} {U V : C ⥤ C} {U' V' : D ⥤ D}

section
variable {E : Type*} [Category* E] [Preadditive E]
    (P : Frame N U a) (Q : Frame M U' a) [Fintype S]
    (F : C ⥤ E) (G : D ⥤ E) [F.Additive] [G.Additive]
    (w : ∀ i, F.obj (N i) ≅ G.obj (M i))

/-- Identify the two direct sums, one slot at a time. -/
def compare (i : I) : F.obj (U.obj (N i)) ⟶ G.obj (U'.obj (M i)) :=
  ∑ s, F.map (P.ret i s) ≫ (w (a.target i s)).hom ≫ G.map (Q.inc i s)

theorem inc_compare (i : I) (s : S) :
    F.map (P.inc i s) ≫ P.compare Q F G w i =
    (w (a.target i s)).hom ≫ G.map (Q.inc i s) := by
  unfold compare
  rw [Preadditive.comp_sum, Finset.sum_eq_single s]
  · cases e : a.valid i s
    · rw [(P.absent i s e).1,(Q.absent i s e).1,F.map_zero,G.map_zero,
        Limits.zero_comp,Limits.comp_zero]
    rw [← assoc,← F.map_comp,P.exact i s e,F.map_id,id_comp]
  · intro t _ ne
    rw [← assoc,← F.map_comp,P.orthogonal i s t ne.symm,F.map_zero,Limits.zero_comp]
  · simp

theorem compare_symm (h : P.Complete) (i : I) :
    P.compare Q F G w i ≫ Q.compare P G F (fun j => (w j).symm) i = 𝟙 _ := by
  conv_lhs => lhs; unfold compare
  rw [Preadditive.sum_comp]
  simp only [assoc,inc_compare,Iso.symm_hom,Iso.hom_inv_id_assoc,← F.map_comp,
    ← F.map_sum,h i,F.map_id]

/-- A common system of slots compares objects even if some slots vanish. -/
def compareIso (h : P.Complete) (k : Q.Complete) (i : I) :
    F.obj (U.obj (N i)) ≅ G.obj (U'.obj (M i)) where
  hom := P.compare Q F G w i
  inv := Q.compare P G F (fun j => (w j).symm) i
  hom_inv_id := P.compare_symm Q F G w h i
  inv_hom_id := Q.compare_symm P G F (fun j => (w j).symm) k i

end

variable {F : C ⥤ D} (w : ∀ i, M i ≅ F.obj (N i))
    (P : Frame N U a) (Q : Frame M U' a)

/-- The intertwiner carries each inclusion into its specified partner. -/
def Matches (p : F ⋙ U' ≅ U ⋙ F) : Prop :=
  ∀ i s, TransportSquare.Commutes (w (a.target i s)) (step (w i) p) (P.inc i s) (Q.inc i s)


variable {k : Type*} [Field k] {P Q w}
    {p : F ⋙ U' ≅ U ⋙ F} {q : F ⋙ V' ≅ V ⋙ F}
    {R : Frame N V b} {L : Frame M V' b}

theorem exists_matches [Fintype S] [Linear k C] [Linear k D]
    [F.Additive] [F.Linear k] [U.Additive] [U.Linear k] [U'.Additive] [U'.Linear k]
    (d : SchurGenerators k I C) (hd : d.obj = N) (w : ∀ i, M i ≅ F.obj (N i))
    (hc : P.Complete) (hc' : Q.Complete) :
    ∃ p : F ⋙ U' ≅ U ⋙ F, Matches w P Q p := by
  obtain ⟨p,t⟩ := d.intertwiner (U := U) (V := U') hd w
    (Q.compareIso P (𝟭 D) F w hc' hc)
  refine ⟨p,fun i s => ?_⟩
  rw [t]
  exact Q.inc_compare P (𝟭 D) F w i s

theorem matches_trivial (w : ∀ i, M i ≅ F.obj (N i)) :
    Matches w (trivial N) (trivial M) (one F) := by
  intro i s
  rw [step_one]
  simp [TransportSquare.Commutes,trivial,Transition.trivial]

namespace Matches

theorem mul [V.Additive] [V'.Additive] (h : Matches w P Q p) (l : Matches w R L q) :
    Matches w (P.mul R) (Q.mul L) (ActionComparison.mul p q) := by
  rintro i ⟨s,t⟩
  rw [step_mul]
  exact (l _ t).comp ((h i s).map q)

theorem inclusion [DecidableEq I] [F.Additive] (h : Matches w P Q p) (i j : I) (s : S) :
    TransportSquare.Commutes (w j) (step (w i) p) (P.inclusion i j s) (Q.inclusion i j s) := by
  by_cases e : j = a.target i s
  · subst j
    rw [inclusion_self,inclusion_self]
    exact h i s
  rw [P.inclusion_zero i j s e,Q.inclusion_zero i j s e]
  simp [TransportSquare.Commutes]

/-- Equality of the two coefficient arrays makes the naturality square
commute on every summand. -/
theorem at_of_represents [DecidableEq I] [Fintype S] [Fintype T]
    [Linear k C] [Linear k D] [F.Additive] [F.Linear k]
    (h : Matches w P Q p) (l : Matches w R L q) (hc : Q.Complete)
    {f : U ⟶ V} {g : U' ⟶ V'} {m : Entries k I S T}
    (x : P.Represents R f m) (y : Q.Represents L g m) (i : I) :
    At p q f g (N i) := by
  apply (at_iff (w i) p q f g).mpr
  apply hc.ext i
  intro s
  apply (h i s).pre
  have t := x i (a.target i s) s
  have u := y i (a.target i s) s
  rw [inclusion_self] at t u
  rw [t,u]
  unfold TransportSquare.Commutes
  rw [F.map_sum,Preadditive.sum_comp,Preadditive.comp_sum]
  exact Finset.sum_congr rfl (fun j _ => (l.inclusion i _ j).smul (m i s j))

end Matches

end CatLib.Transition.Frame
