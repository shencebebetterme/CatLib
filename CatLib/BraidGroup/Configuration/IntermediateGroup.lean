/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 17:30:19 +08:00
-/
module

public import CatLib.BraidGroup.Configuration.Intermediate
public import CatLib.BraidGroup.Configuration.ClassifyingSpace

/-! # The braid group of an intermediate configuration space

Forgetting the remaining labels embeds the fundamental group into the
Artin group. Its image is precisely the inverse image of the allowed
permutations. We keep the convention that the left path is traversed first.
-/

@[expose] public section
noncomputable section
namespace CatLib.PlaneConfiguration
open ArtinBraid Equiv Function MulOpposite
open Path.Homotopic.Quotient renaming mk → pathClass

variable {n : ℕ}

theorem empty_loops : Subsingleton (Loops 0) := by
  have h : ∀ p : FundamentalGroup (Unordered 0) (base 0), p = 1 := by
    intro p
    induction p using loop_induction with
    | mk γ =>
      apply CategoryTheory.End.ext
      exact (congrArg pathClass (Path.ext (funext fun t =>
        Unordered.ext (funext fun k => k.elim0)))).trans (Path.Homotopic.Quotient.mk_refl _)
  exact ⟨fun a b => unop_injective ((h _).trans (h _).symm)⟩

/-- Artin's presentation, including the configuration with no points. -/
def artinLoops : ∀ n, GroupOn n ≃* Loops n
  | 0 => by
    have := ArtinBraid.subsingleton_of_le_one (n := 0) (by decide)
    have := empty_loops
    let _ : Unique (GroupOn 0) := uniqueOfSubsingleton 1
    let _ : Unique (Loops 0) := uniqueOfSubsingleton 1
    exact MulEquiv.ofUnique
  | m+1 => artinEquiv m

theorem permutation_loops (b : GroupOn n) :
    strandPermutation n (strandMulEquiv n (artinLoops n b)) = endpointPerm n b := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ m => exact strandPermutation_artinStrands b

namespace Intermediate
variable (H : Subgroup (Perm (Fin n)))

def point : Intermediate H := mark H (origin n).val

theorem erase_point : erase H (point H) = base n := (origin n).property

abbrev Paths := (FundamentalGroup (Intermediate H) (point H))ᵐᵒᵖ

def forgetLoop : Paths H →* Loops n :=
  MonoidHom.op (FundamentalGroup.mapOfEq (erase H) (erase_point H))

theorem forgetLoop_injective : Injective (forgetLoop H) := by
  intro a b h
  have e := congrArg (fun p : Loops n =>
    p.unop.toPath.cast (erase_point H) (erase_point H)) h
  apply unop_injective
  apply CategoryTheory.End.ext
  apply (covering_erase H).injective_path_homotopic_map
  change (FundamentalGroup.mapOfEq (erase H) (erase_point H) a.unop).toPath.cast _ _ =
    (FundamentalGroup.mapOfEq (erase H) (erase_point H) b.unop).toPath.cast _ _ at e
  rw [FundamentalGroup.mapOfEq_apply,FundamentalGroup.mapOfEq_apply] at e
  change ((a.unop.toPath.map (erase H)).cast _ _).cast _ _ =
    ((b.unop.toPath.map (erase H)).cast _ _).cast _ _ at e
  erw [Path.Homotopic.Quotient.cast_cast,Path.Homotopic.Quotient.cast_cast,
    Path.Homotopic.Quotient.cast_rfl_rfl,Path.Homotopic.Quotient.cast_rfl_rfl] at e
  exact e

theorem forgetLoop_range (a : StrandClass n) :
    a.forget ∈ (forgetLoop H).range ↔ strandPermutation n a ∈ H := by
  let u : (erase H) ⁻¹' {base n} := ⟨point H,erase_point H⟩
  let v : (erase H) ⁻¹' {base n} := ⟨mark H a.endpoint.val,a.endpoint.property⟩
  let p := a.path.map ⟨mark H,continuous_mark H⟩
  have eq : p.map (erase H) = a.forget.unop.toPath.cast u.property v.property := by
    change p.map _ = ((a.path.map ⟨sort,continuous_sort⟩).cast _ _).cast _ _
    erw [Path.Homotopic.Quotient.cast_cast,Path.Homotopic.Quotient.cast_rfl_rfl]
    obtain ⟨γ,hγ⟩ : ∃ γ, pathClass γ = a.path := Quotient.exists_rep _
    dsimp only [p]
    rw [← hγ]
    rfl
  have same : u = v ↔ strandPermutation n a ∈ H := by
    change _ ↔ (labels a.endpoint)⁻¹ ∈ H
    rw [inv_mem_iff,Subtype.ext_iff]
    change mark H _ = mark H _ ↔ _
    rw [mark_eq]
    constructor
    · rintro ⟨q,hq⟩
      exact (labels_relabel q.val hq.symm).symm ▸ q.property
    exact fun h => ⟨⟨_,h⟩,relabel_labels _⟩
  constructor
  · rintro ⟨b,hb⟩
    apply same.mp
    have e := (covering_erase H).monodromy_eq_of_map_eq
      (ex := u) (ey := v) (γ := a.forget.unop.toPath) p eq
    rw [← hb] at e
    refine Eq.trans (Eq.symm ?_) e
    apply (covering_erase H).monodromy_eq_of_map_eq b.unop.toPath
    change _ = (FundamentalGroup.mapOfEq _ _ b.unop).toPath.cast _ _
    rw [FundamentalGroup.mapOfEq_apply]
    change _ = ((b.unop.toPath.map (erase H)).cast _ _).cast _ _
    erw [Path.Homotopic.Quotient.cast_cast,Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  intro h
  have hx := congrArg Subtype.val (same.mpr h)
  refine ⟨op (FundamentalGroup.fromPath (p.cast rfl hx)),unop_injective ?_⟩
  change FundamentalGroup.mapOfEq _ _ _ = _
  rw [FundamentalGroup.mapOfEq_apply]
  apply CategoryTheory.End.ext
  change ((p.cast rfl hx).map (erase H)).cast _ _ = _
  erw [Path.Homotopic.Quotient.map_cast,eq,Path.Homotopic.Quotient.cast_cast,
    Path.Homotopic.Quotient.cast_cast,Path.Homotopic.Quotient.cast_rfl_rfl]

theorem mem_forgetLoop (b : GroupOn n) :
    artinLoops n b ∈ (forgetLoop H).range ↔ endpointPerm n b ∈ H := by
  rw [← permutation_loops,← forgetLoop_range]
  change _ ↔ (strandMulEquiv n).symm (strandMulEquiv n _) ∈ _
  rw [MulEquiv.symm_apply_apply]

def readLoop : Paths H →* H.comap (endpointPerm n) :=
  ((artinLoops n).symm.toMonoidHom.comp (forgetLoop H)).codRestrict _ fun a => by
    apply (mem_forgetLoop H _).mp
    rw [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.apply_symm_apply]
    exact ⟨a,rfl⟩

/-- The isomorphism with the subgroup of braids preserving a partial labelling. -/
def artin : Paths H ≃* H.comap (endpointPerm n) :=
  MulEquiv.ofBijective (readLoop H) (by
    constructor
    · exact fun _ _ h => forgetLoop_injective H
        ((artinLoops n).symm.injective (congrArg Subtype.val h))
    rintro ⟨b,hb⟩
    obtain ⟨a,ha⟩ := (mem_forgetLoop H b).mpr hb
    exact ⟨a,Subtype.ext ((congrArg (artinLoops n).symm ha).trans
      ((artinLoops n).symm_apply_apply b))⟩)

@[simp] theorem artin_forget (a : Paths H) :
    artinLoops n (artin H a).val = forgetLoop H a :=
  (artinLoops n).apply_symm_apply _

theorem classifies : IsEilenbergMacLaneOne (H.comap (endpointPerm n)) (Intermediate H) := by
  apply IsEilenbergMacLaneOne.of_basepoint ((MulEquiv.inv' _).trans (artin H))
  intro y k hk
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  exact subsingleton_homotopyGroup_of_isCoveringMap (covering_mark H) (onto H) _ y

end Intermediate
end CatLib.PlaneConfiguration
