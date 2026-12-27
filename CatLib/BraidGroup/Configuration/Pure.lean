/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/ConfigurationSpace/PureFundamentalGroup.
-/
module

public import CatLib.BraidGroup.Configuration.Strands
public import CatLib.BraidGroup.Configuration.Presentation
public import CatLib.BraidGroup.Pure.Combing

/-! # Labelled configurations and pure braids

The inverse of the endpoint labelling is the usual endpoint permutation, since we
concatenate paths from left to right. A closed motion of ordered configurations gives
exactly a geometric braid with trivial permutation.
-/

@[expose] public section

open Function Equiv Filter Topology MulOpposite CatLib.Garside.Perm CatLib.ArtinBraid
open Path.Homotopic.Quotient renaming mk → pathClass
open scoped unitInterval

namespace CatLib.PlaneConfiguration

noncomputable section

variable {n m : ℕ}

theorem Strands.mkClass_surjective : Surjective (mkClass (n := n)) := by
  rintro ⟨y,q⟩
  obtain ⟨a,ha⟩ : ∃ a, pathClass a = q := Quotient.exists_rep _
  exact ⟨⟨y,a⟩,by subst q;rfl⟩

lemma labels_stack (a b : Strands n) :
    labels (a.stack b).endpoint = labels b.endpoint * labels a.endpoint := by
  apply labels_relabel
  change relabel (labels a.endpoint) b.endpoint.val = _
  rw [← relabel_labels b.endpoint]
  rfl

def strandPermutation (n : ℕ) : StrandClass n →* Perm (Fin n) :=
  MonoidHom.mk' (fun a => (labels a.endpoint)⁻¹) (by
    intro a b
    obtain ⟨a,rfl⟩ := Strands.mkClass_surjective a
    obtain ⟨b,rfl⟩ := Strands.mkClass_surjective b
    rw [← Strands.mkClass_stack]
    exact (congrArg Inv.inv (labels_stack a b)).trans (mul_inv_rev ..))

def rotatedStrands (i : Fin m) : Strands (m+1) where
  endpoint :=
    ⟨relabel (adjSwap i) (origin (m+1)).val, (sort_relabel _ _).trans (origin _).property⟩
  path := {
    toFun := fun t => ⟨rotate i t, rotate_injective i t⟩
    continuous_toFun := ((rotate_continuous i).comp continuous_subtype_val).subtype_mk _
    source' := Subtype.ext (rotate_zero _)
    target' := Subtype.ext (rotate_one _) }

lemma rotatedStrands_forget (i : Fin m) :
    (rotatedStrands i).forget = halfTwist i := by
  ext1
  funext t
  rw [halfTwist_apply,project_eq (rotate_injective _ _)]
  rfl

def artinStrands (m : ℕ) : GroupOn (m+1) ≃* StrandClass (m+1) :=
  (artinEquiv m).trans (strandMulEquiv (m+1))

theorem artinStrands_generator (i : Fin m) :
    artinStrands m (GroupOn.σ i) = (rotatedStrands i).mkClass := by
  change strandMulEquiv _ (artinEquiv m _) = _
  rw [artinEquiv_generator, ← rotatedStrands_forget]
  exact (strandEquiv _).left_inv (rotatedStrands i).mkClass

theorem strandPermutation_artinStrands (b : GroupOn (m+1)) :
    strandPermutation _ (artinStrands m b) = endpointPerm _ b := by
  have h : (strandPermutation _).comp (artinStrands m).toMonoidHom = endpointPerm _ := by
    apply GroupOn.hom_ext
    intro i
    change strandPermutation _ (artinStrands m (GroupOn.σ i)) = _
    rw [artinStrands_generator]
    change (labels (rotatedStrands i).endpoint)⁻¹ = _
    rw [labels_relabel (adjSwap i) rfl,adjSwap_inv]
    ext k
    rw [adjSwap_val,GroupOn.endpointPerm_σ_apply_val]
  exact DFunLike.congr_fun h b

abbrev PureLoops (n : ℕ) := (FundamentalGroup (Ordered n) (origin n).val)ᵐᵒᵖ

def toStrands (n : ℕ) : PureLoops n →* StrandClass n :=
  MonoidHom.mk' (fun a => ⟨origin n,FundamentalGroup.toPath a.unop⟩) (by
    intro a b
    apply StrandClass.forget_injective
    change _ = (strandMulEquiv n).symm (_ * _)
    rw [map_mul]
    apply MulOpposite.unop_injective
    apply CategoryTheory.End.ext
    change ((Path.Homotopic.Quotient.trans (FundamentalGroup.toPath a.unop)
      (FundamentalGroup.toPath b.unop)).map _).cast _ _ = _
    obtain ⟨p,hp⟩ : ∃ p, pathClass p = FundamentalGroup.toPath a.unop := Quotient.exists_rep _
    obtain ⟨q,hq⟩ : ∃ q, pathClass q = FundamentalGroup.toPath b.unop := Quotient.exists_rep _
    change _ = (Path.Homotopic.Quotient.trans
      (((FundamentalGroup.toPath a.unop).map ⟨sort,continuous_sort⟩).cast _ _)
      (((FundamentalGroup.toPath b.unop).map ⟨sort,continuous_sort⟩).cast _ _))
    rw [← hp,← hq]
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast,Path.map_trans]
    rfl)

theorem toStrands_injective (n : ℕ) : Injective (toStrands n) := by
  intro a b h
  change (⟨origin n,FundamentalGroup.toPath a.unop⟩ : StrandClass n) =
    ⟨origin n,FundamentalGroup.toPath b.unop⟩ at h
  exact unop_injective (CategoryTheory.End.ext (eq_of_heq (StrandClass.mk.inj h).2))

theorem mem_range_toStrands (a : StrandClass n) :
    a ∈ (toStrands n).range ↔ strandPermutation n a = 1 := by
  constructor
  · rintro ⟨b,rfl⟩
    exact inv_eq_one.mpr (labels_relabel 1 rfl)
  · intro h
    have he : a.endpoint = origin n := by
      have e : labels a.endpoint = 1 := inv_eq_one.mp h
      exact Subtype.ext ((relabel_labels a.endpoint).symm.trans
        (congrArg (fun p => relabel p (origin n).val) e))
    obtain ⟨x,p⟩ := a
    change x = origin n at he
    subst x
    exact ⟨op (FundamentalGroup.fromPath p),rfl⟩

def pureToArtin (m : ℕ) : PureLoops (m+1) →* (endpointPerm (m+1)).ker :=
  ((artinStrands m).symm.toMonoidHom.comp (toStrands (m+1))).codRestrict _ (by
    intro b
    change endpointPerm _ ((artinStrands m).symm (toStrands _ b)) = 1
    rw [← strandPermutation_artinStrands, MulEquiv.apply_symm_apply]
    exact (mem_range_toStrands _).mp ⟨b,rfl⟩)

def pureEquiv (m : ℕ) : PureLoops (m+1) ≃* (endpointPerm (m+1)).ker :=
  MulEquiv.ofBijective (pureToArtin m) (by
    constructor
    · intro a b h
      exact toStrands_injective _ ((artinStrands m).symm.injective (congrArg Subtype.val h))
    · rintro ⟨b,hb⟩
      have h : artinStrands m b ∈ (toStrands _).range :=
        (mem_range_toStrands _).mpr ((strandPermutation_artinStrands b).trans hb)
      obtain ⟨a,ha⟩ := h
      refine ⟨a, Subtype.ext ?_⟩
      change (artinStrands m).symm (toStrands _ a) = b
      rw [ha, MulEquiv.symm_apply_apply])

/-- Forget the numbering of the moving points. -/
def forget (n : ℕ) : PureLoops n →* Loops n :=
  (strandMulEquiv n).symm.toMonoidHom.comp (toStrands n)

theorem forget_injective (n : ℕ) : Injective (forget n) :=
  (strandMulEquiv n).symm.injective.comp (toStrands_injective n)

theorem artinEquiv_pureEquiv (b : PureLoops (m+1)) :
    artinEquiv m (pureEquiv m b) = forget _ b := by
  change artinEquiv m ((artinEquiv m).symm ((strandMulEquiv _).symm (toStrands _ b))) = _
  rw [MulEquiv.apply_symm_apply]
  rfl

theorem forget_range (m : ℕ) :
    (forget (m+1)).range = (endpointPerm (m+1)).ker.map (artinEquiv m).toMonoidHom := by
  ext b
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨_,(pureEquiv m a).property,artinEquiv_pureEquiv a⟩
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨a,ha⟩ := (pureEquiv m).surjective ⟨b,hb⟩
    exact ⟨a,(artinEquiv_pureEquiv a).symm.trans
      (congrArg (fun x : (endpointPerm (m+1)).ker => artinEquiv m x.val) ha)⟩

open scoped SemidirectProduct in
def combing (m : ℕ) :
    PureLoops (m+1) ≃* FreeGroup (Fin m) ⋊[ArtinBraid.pureArtin m] ↥((endpointPerm m).ker) :=
  (pureEquiv m).trans (ArtinBraid.combing m)

end
end CatLib.PlaneConfiguration
