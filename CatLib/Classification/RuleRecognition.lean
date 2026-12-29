/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:11:47 +08:00
-/
module

public import CatLib.Classification.RealizedRules
public import CatLib.Classification.Modular.RelabelClasses

/-! # Recognition from the structure constants of a based ring

The test accepts entries of different ranks. It discards the wrong
sizes before comparing any permutations. For a separated list covering
a rank, a nonempty result is a singleton. Actual models of the entries
give the reverse implication in any two category universes.
-/

@[expose] public section
namespace CatLib.FusionTable
open CategoryTheory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
universe u v

variable {n m : ℕ} {t : FusionTable n} {a d} (h : t.Laws a d)

instance decidableRelabels (t : FusionTable n) (s : FusionTable m) :
    Decidable (Relabels t s) :=
  if e : n = m then by
    subst m
    exact inferInstanceAs (Decidable (t.Isomorphic s))
  else
    isFalse fun f => e ((Nat.card_fin n).symm.trans ((Nat.card_congr f.choose).trans (Nat.card_fin m)))

namespace Entry

variable {ι : Type*} (rows : ι → Entry) (sep : Separated rows)
    (models : ∀ i, Realization.{1,0} ℂ (rows i).laws)
    (cover : ∀ P : FusionModel.{u,v,0} ℂ, Nat.card (SimpleClass P.carrier) = n → Supported rows P)

include sep in
theorem unique_match {I : Type*} {N : I → I → I → ℕ}
    (exists_row : ∃ i, Relabels N (rows i).table) :
    ∃! i, Relabels N (rows i).table := by
  obtain ⟨i,hi⟩ := exists_row
  exact ⟨i,hi,fun _ hj => sep _ _ (hj.symm.trans hi)⟩

include sep models cover in
theorem realization_iff :
    Nonempty (Realization.{u,v} ℂ h) ↔ ∃! i, Relabels t (rows i).table := by
  constructor
  · rintro ⟨P⟩
    obtain ⟨i,e⟩ := (supported_iff_relabels rows ⟨P.C⟩).mp (cover ⟨P.C⟩ P.rank)
    exact unique_match rows sep ⟨i,P.relabels.symm.trans e⟩
  · rintro ⟨i,e,_⟩
    exact ⟨((models i).relabel h e.symm).resize.{u,v}⟩

variable [Fintype ι]

/-- The rows matching a given table. No categorical input is used. -/
def candidates (t : FusionTable n) : Finset ι :=
  Finset.univ.filter fun i => Relabels t (rows i).table

@[simp] theorem mem_candidates {i : ι} :
    i ∈ candidates rows t ↔ Relabels t (rows i).table := by
  simp [candidates]

include sep in
theorem candidates_singleton {i : ι} (e : Relabels t (rows i).table) :
    candidates rows t = {i} := by
  ext j
  rw [mem_candidates,Finset.mem_singleton]
  exact ⟨fun f => sep _ _ (f.symm.trans e), fun h => h.symm ▸ e⟩

include sep models cover in
theorem candidates_iff :
    (candidates rows t).Nonempty ↔ Nonempty (Realization.{u,v} ℂ h) := by
  rw [realization_iff h rows sep models cover]
  refine ⟨fun h => unique_match rows sep ?_,?_⟩
  · exact ⟨h.choose,(mem_candidates _).mp h.choose_spec⟩
  · exact fun ⟨i,e,_⟩ => ⟨i,(mem_candidates _).mpr e⟩

end Entry
end CatLib.FusionTable
