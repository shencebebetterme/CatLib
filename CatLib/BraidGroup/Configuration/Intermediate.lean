/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 17:28:34 +08:00
-/
module

public import CatLib.BraidGroup.Configuration.Strands
public import CatLib.BraidGroup.Configuration.Asphericity

/-! # Intermediate covers of plane configurations

Forget the labelling of a configuration up to a subgroup of permutations.
For example the subgroup preserving the colors of the labels allows
permutations within each color. The two projections are finite covers.
-/

@[expose] public section
noncomputable section
namespace CatLib.PlaneConfiguration
open Equiv Function Filter Topology

variable {n : ℕ} (H : Subgroup (Perm (Fin n)))

def labelling : Setoid (Ordered n) where
  r x y := ∃ p : H, relabel p x = y
  iseqv := {
    refl := fun _ => ⟨1,rfl⟩
    symm := by
      rintro x _ ⟨p,rfl⟩
      exact ⟨p⁻¹,Subtype.ext (funext fun i => by simp [relabel])⟩
    trans := by
      rintro x _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
      exact ⟨p*q,rfl⟩ }

/-- Ordered points up to the allowed relabellings. -/
abbrev Intermediate := Quotient (labelling H)

namespace Intermediate

def mark : Ordered n → Intermediate H := Quotient.mk _

theorem mark_eq {x y : Ordered n} : mark H x = mark H y ↔ ∃ p : H, relabel p x = y :=
  Quotient.eq

theorem onto : Surjective (mark H) := Quotient.exists_rep

theorem continuous_mark : Continuous (mark H) := continuous_quotient_mk'

private theorem saturation (U : Set (Ordered n)) :
    mark H ⁻¹' (mark H '' U) = ⋃ p : H, relabel p ⁻¹' U := by
  ext x
  simp only [Set.mem_preimage,Set.mem_image,Set.mem_iUnion]
  constructor
  · rintro ⟨y,hy,h⟩
    obtain ⟨p,rfl⟩ := (mark_eq H).mp h.symm
    exact ⟨p,hy⟩
  rintro ⟨p,hp⟩
  exact ⟨_,hp,((mark_eq H).mpr ⟨p,rfl⟩).symm⟩

theorem open_mark : IsOpenMap (mark H) := by
  intro U hU
  change IsOpen (mark H ⁻¹' (mark H '' U))
  rw [saturation]
  exact isOpen_iUnion fun p => hU.preimage (continuous_relabel _)

theorem closed_mark : IsClosedMap (mark H) := by
  intro U hU
  rw [← isQuotientMap_quotient_mk'.isClosed_preimage]
  change IsClosed (mark H ⁻¹' (mark H '' U))
  rw [saturation]
  exact isClosed_iUnion_of_finite fun p => hU.preimage (continuous_relabel _)

theorem openQuotient : IsOpenQuotientMap (mark H) :=
  ⟨onto H,continuous_mark H,open_mark H⟩

instance : T2Space (Intermediate H) := by
  rw [t2Space_iff_of_isOpenQuotientMap (openQuotient H)]
  have eq : {q : Ordered n × Ordered n | mark H q.1 = mark H q.2} =
      ⋃ p : H, {q | relabel p q.1 = q.2} := by
    ext q
    simp [mark_eq]
  rw [eq]
  exact isClosed_iUnion_of_finite fun p =>
    isClosed_eq ((continuous_relabel _).comp continuous_fst) continuous_snd

/-- Forget all remaining labels. -/
def erase : C(Intermediate H, Unordered n) where
  toFun := Quotient.lift sort (by rintro _ _ ⟨p,rfl⟩; exact (sort_relabel ..).symm)
  continuous_toFun := continuous_sort.quotient_lift _

@[simp] theorem erase_mark (x : Ordered n) : erase H (mark H x) = sort x := rfl

theorem local_erase : IsLocalHomeomorph (erase H) := by
  have ho : IsOpenMap (erase H) := (openQuotient H).isOpenMap_iff.mpr isOpenMap_sort
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro y
  obtain ⟨x,rfl⟩ := onto H y
  obtain ⟨U,hu,hx,i⟩ := isLocalHomeomorph_sort.isLocallyInjective x
  refine ⟨_,(open_mark H _ hu).mem_nhds (Set.mem_image_of_mem _ hx),
    IsOpenEmbedding.of_continuous_injective_isOpenMap
      ((erase H).continuous.comp continuous_subtype_val) ?_
      (ho.comp (open_mark H _ hu).isOpenMap_subtype_val)⟩
  rintro ⟨_,a,ha,rfl⟩ ⟨_,b,hb,rfl⟩ h
  exact Subtype.ext (congrArg (mark H) (i ha hb h))

theorem covering_mark : IsCoveringMap (mark H) := by
  have hl : IsLocalHomeomorph (mark H) :=
    IsLocalHomeomorph.of_comp (g := erase H) isLocalHomeomorph_sort (local_erase H)
      (continuous_mark H)
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  apply (closed_mark H).isCoveringMapOn_of_isLocalHomeomorphOn _ hl.isLocalHomeomorphOn
  intro y _
  obtain ⟨x,rfl⟩ := onto H y
  apply (Set.finite_range fun p : H => relabel p x).subset
  exact fun z hz => (mark_eq H).mp (show mark H z = mark H x from hz).symm

theorem covering_erase : IsCoveringMap (erase H) := by
  have hc : IsClosedMap (erase H) := by
    intro U hU
    rw [← (onto H).image_preimage U,Set.image_image]
    exact isClosedMap_sort _ (hU.preimage (continuous_mark H))
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  apply hc.isCoveringMapOn_of_isLocalHomeomorphOn _ (local_erase H).isLocalHomeomorphOn
  intro x _
  apply (Set.finite_range fun p => mark H (relabel p (ordered x))).subset
  intro y hy
  obtain ⟨a,rfl⟩ := onto H y
  obtain ⟨p,hp⟩ := sort_eq_iff.mp (show sort a = x from hy)
  exact ⟨p,congrArg (mark H) (Subtype.ext hp.symm)⟩

instance : PathConnectedSpace (Intermediate H) := by
  have := pathConnectedSpace n
  exact (onto H).pathConnectedSpace (continuous_mark H)

end Intermediate
end CatLib.PlaneConfiguration
