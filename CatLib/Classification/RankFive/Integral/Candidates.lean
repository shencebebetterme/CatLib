/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:36:15 +08:00
-/
module

public import CatLib.Classification.RankFive.Integral.Numbering
public import CatLib.Classification.RankFive.Integral.Verification
public import CatLib.FusionCategory.Codegree.TraceCongruence
public import CatLib.FusionCategory.Grothendieck.RelabelInvariants

/-! # Numbered candidates in the rank-five integral sieve -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Integral
open CategoryTheory FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000

/-- A numbering together with the data of a single arithmetic candidate. -/
structure Numbered (C : Type*) [Category* C] [FusionCategory ℂ C] (r : Record) where
  e : Fin 5 ≃ SimpleClass C
  unit : e 0 = fusionUnitClass ℂ
  rule : categoryTable ℂ e = r.rule
  laws : r.rule.Laws 0 r.flip.atLabel
  dims : ∀ i, fusionFPDim ℂ (e i).rep = r.profile.dims i
  total : fusionGlobalFPDim (C := C) ℂ = r.profile.total

abbrev Witness (C : Type*) [Category* C] [FusionCategory ℂ C] (q : Residual) :=
  Numbered C q.record

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

theorem Numbered.weakly_integral {q : Record} (w : Numbered C q) :
    IsWeaklyIntegralFusion (C := C) ℂ :=
  ⟨q.profile.total,w.total⟩

theorem Numbered.of_eq {p : Profile} {u : Flip} {x : Cube} {r : Record}
    {A : Prop} (h : Labelled p u x A)
    {e : Fin 5 ≃ SimpleClass C} (unit : e 0 = fusionUnitClass ℂ)
    (tab : categoryTable ℂ e = x.rule u) (dim : ∀ i, fusionFPDim ℂ (e i).rep = p.dims i)
    (total : fusionGlobalFPDim (C := C) ℂ = p.total) (eq : Record.mk p u x = r) :
    Nonempty (Numbered C r) := by
  subst r
  exact ⟨⟨e,unit,tab,h.laws,dim,total⟩⟩

theorem cases_of_labelled {p : Profile} {u : Flip} {x : Cube} (h : Labelled p u x)
    {e : Fin 5 ≃ SimpleClass C} (unit : e 0 = fusionUnitClass ℂ)
    (tab : categoryTable ℂ e = x.rule u) (dim : ∀ i, fusionFPDim ℂ (e i).rep = p.dims i)
    (total : fusionGlobalFPDim (C := C) ℂ = p.total)
    (tr : ((x.rule u).codegreeMatrix ^ 4).trace % 3 = ((x.rule u).codegreeMatrix ^ 2).trace % 3) :
    (∃ m, Relabels (categoryRule ℂ C) (table m) ∧ Registered m p.total) ∨ ∃ q, Nonempty (Witness C q) := by
  let r : Record := ⟨p,u,x⟩
  have mem : r ∈ records := mem_records h.profile h.flip h.dual h.entries h.laws
  rcases record_cases mem tr with ⟨m,iso,registered⟩ | ⟨q,eq⟩
  · have rel := (categoryTable_relabels ℂ e).symm.trans
      (show Relabels (categoryTable ℂ e) (table m) from tab.symm ▸ iso)
    exact .inl ⟨m,rel,registered⟩
  · exact .inr ⟨q,Numbered.of_eq h unit tab dim total eq⟩

end CatLib.RankFive.Integral
