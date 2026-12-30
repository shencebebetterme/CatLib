/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:07:15 +08:00
-/
module

public import CatLib.Models.RankFour.InvolutionSymbols

/-! # The generating recoupling entries for a free involution

Enumerate just the supported recouplings with no unit input and either
an invertible input or three copies of the generator. The same list
construction works for both permutations of the noninvertibles under
duality.
-/

@[expose] public section
namespace CatLib.RankFour.FreeInvolution

/-- Enumerate supported channels on the generating triples. -/
def generatingEntries (paired : Bool) : List Index :=
  let nonunits : List Label := [1,2,3]
  let labels : List Label := [0,1,2,3]
  nonunits.flatMap fun a => nonunits.flatMap fun b => nonunits.flatMap fun c =>
    if a = 1 ∨ b = 1 ∨ c = 1 ∨ (a = 2 ∧ b = 2 ∧ c = 2) then
      (labels.filter (fun x => allows paired a b x)).flatMap fun x =>
        (labels.filter (fun y => allows paired b c y)).flatMap fun y =>
          (labels.filter (fun d => allows paired x c d ∧ allows paired a y d)).map fun d =>
            (a,b,c,d,x,y)
    else []

/-- Entries in the generated list determine every admissible associator. -/
theorem Admissible.ext_generatingEntries {paired : Bool} {F G : Symbol}
    (h : Admissible paired F) (k : Admissible paired G)
    (same : ∀ u ∈ generatingEntries paired, coeff F u = coeff G u) : F = G := by
  refine h.ext_entries k ?_ same
  intro a b c d x y nonunit gen ok
  have all : ∀ i : Label, i ∈ [0,1,2,3] := by decide
  have nz : ∀ i : Label, i ≠ 0 → i ∈ [1,2,3] := by decide
  simp only [generatingEntries,List.mem_flatMap]
  refine ⟨a,nz a (fun e => nonunit (.inl e)),b,nz b (fun e => nonunit (.inr (.inl e))),
    c,nz c (fun e => nonunit (.inr (.inr e))),?_⟩
  simp only [ite_eq_left gen,List.mem_flatMap,List.mem_filter,List.mem_map,decide_eq_true_eq]
  exact ⟨x,⟨all _,ok.1⟩,y,⟨all _,ok.2.2.1⟩,d,⟨all _,ok.2.1,ok.2.2.2⟩,rfl⟩

end CatLib.RankFour.FreeInvolution
