/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R1461–1462.
-/
module

public import CatLib.AlgebraicTopology.Blob.Circle.Complex
public import CatLib.CategoryTheory.Homological.ZeroQuotient

@[expose] public section

/-! # Local relations and the zeroth homology of the circle blob complex

The degree-zero fields have no marked blobs. A local relation is a field supported
away from the endpoints of a single arc that vanishes upon evaluation in this arc.
Forgetting this arc in a degree-one diagram imposes exactly this relation.
-/

open CategoryTheory Function DirectSum

namespace CatLib.BlobComplex.Circle

noncomputable section

open Classical

universe u v w

variable (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C]

/-- A field relation can be supported in any proper arc. -/
def localRelations : Submodule k (Fields k C) :=
  ⨆ J : Arc, avoiding k (fun _ : Fin 1 => J) ⊓ LinearMap.ker (evaluateWithin k J)

/-- The skein module of the circle, defined using arc evaluations alone. -/
abbrev SkeinModule := Fields k C ⧸ localRelations k C

def noArcs : Config 0 :=
  ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩

theorem labels_noArcs (x : Fields k C) : x ∈ blobLabels k C noArcs.1 :=
  (mem_blobLabels k).mpr ⟨fun _ _ i => i.elim0, fun i => i.elim0⟩

/-- A field regarded as a diagram with no arcs. -/
def fieldChains : Fields k C →ₗ[k] Chains k C 0 :=
  (orderRelations k C 0).mkQ ∘ₗ
    DirectSum.lof k _ (fun B : Config 0 => ↥(blobLabels k C B.1)) noArcs ∘ₗ
      LinearMap.codRestrict _ LinearMap.id (labels_noArcs k C)

private theorem fieldChains_eq (B : Fin 0 → Arc) (x : Fields k C) :
    fieldChains k C x = gen k B x := by
  have h : B = noArcs.1 := funext fun i => i.elim0
  rw [h, gen_eq k noArcs ⟨x, labels_noArcs k C x⟩]
  rfl

private theorem orderRelations_zero : orderRelations k C 0 = ⊥ := by
  refine bot_unique (Submodule.span_le.mpr ?_)
  rintro _ ⟨B, σ, x, rfl⟩
  have h : σ = 1 := Subsingleton.elim _ _
  subst σ
  simp
  exact sub_self _

/-- Zero-chains consist precisely of fields. -/
def fieldsEquivZero : Fields k C ≃ₗ[k] Chains k C 0 :=
  LinearEquiv.ofBijective (fieldChains k C) <| by
    constructor
    · intro x y he
      apply sub_eq_zero.mp
      have h : fieldChains k C (x - y) = 0 := by rw [map_sub, he, sub_self]
      have h' := (Submodule.Quotient.mk_eq_zero (orderRelations k C 0)).mp h
      rw [orderRelations_zero, Submodule.mem_bot] at h'
      have hh := congrArg (DirectSum.component k _
          (fun B : Config 0 => ↥(blobLabels k C B.1)) noArcs) h'
      rw [LinearMap.comp_apply, DirectSum.component.lof_self, map_zero] at hh
      exact congrArg Subtype.val hh
    · intro z
      obtain ⟨d, rfl⟩ := (orderRelations k C 0).mkQ_surjective z
      induction d using DirectSum.induction_on with
      | zero => exact ⟨0, by simp⟩
      | add _ _ ha hb =>
        obtain ⟨a, ha⟩ := ha
        obtain ⟨b, hb⟩ := hb
        exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩
      | of B x =>
        refine ⟨x.1, ?_⟩
        rw [fieldChains_eq k C B.1, gen_eq k B x, ← DirectSum.lof_eq_of k]
        rfl

private theorem one_arc (B : Fin 1 → Arc) : IsConfiguration B :=
  ⟨injective_of_subsingleton _, fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩

private theorem mem_single_arc (J : Arc) (x : Fields k C) :
    x ∈ blobLabels k C (fun _ : Fin 1 => J) ↔
      x ∈ avoiding k (fun _ : Fin 1 => J) ⊓ LinearMap.ker (evaluateWithin k J) := by
  rw [mem_blobLabels, Submodule.mem_inf, mem_avoiding, LinearMap.mem_ker]
  exact and_congr_right fun _ => ⟨fun h => h 0 (fun _ _ => Subsingleton.elim _ _),
    fun h _ _ => h⟩

theorem boundary_single (B : Fin 1 → Arc) (x : Fields k C) (hx : x ∈ blobLabels k C B) :
    boundary k C 0 (gen k B x) = fieldChains k C x := by
  rw [boundary_gen k (one_arc B) hx]
  simp [← fieldChains_eq]

theorem range_boundary_zero :
    LinearMap.range ((fieldsEquivZero k C).symm.toLinearMap ∘ₗ boundary k C 0) =
      localRelations k C := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    obtain ⟨d, rfl⟩ := (orderRelations k C 1).mkQ_surjective z
    induction d using DirectSum.induction_on with
    | zero => simp
    | add _ _ ha hb => rw [map_add, map_add]; exact add_mem ha hb
    | of B x =>
      rw [← DirectSum.lof_eq_of k]
      change (fieldsEquivZero k C).symm (boundary k C 0 (Submodule.Quotient.mk _)) ∈ _
      rw [← gen_eq k B x, boundary_single k C B.1 x.1 x.2]
      change (fieldsEquivZero k C).symm (fieldsEquivZero k C x.1) ∈ _
      rw [LinearEquiv.symm_apply_apply]
      apply Submodule.mem_iSup_of_mem (B.1 0)
      apply (mem_single_arc k C _ _).mp
      have he : (fun _ : Fin 1 => B.1 0) = B.1 :=
        funext fun i => congrArg _ (Subsingleton.elim _ _)
      rw [he]
      exact x.2
  · refine iSup_le fun J x hx => ?_
    have h := (mem_single_arc k C J x).mpr hx
    refine ⟨gen k (fun _ : Fin 1 => J) x, ?_⟩
    change (fieldsEquivZero k C).symm (boundary k C 0 _) = _
    rw [boundary_single k C _ x h]
    exact (fieldsEquivZero k C).symm_apply_apply x

/-- The canonical projection of zero-chains to the skein module. -/
def toSkeinModule : (blobComplex k C).X 0 ⟶ ModuleCat.of k (SkeinModule k C) :=
  ModuleCat.ofHom ((localRelations k C).mkQ ∘ₗ (fieldsEquivZero k C).symm.toLinearMap)

/-- The local-relation presentation of zeroth blob homology, with the prescribed map
on cycles, over every commutative ring. -/
theorem exists_homology_zero_iso_skeinModule :
    ∃ e : (blobComplex k C).homology 0 ≅ ModuleCat.of k (SkeinModule k C),
      (blobComplex k C).homologyπ 0 ≫ e.hom =
        (blobComplex k C).iCycles 0 ≫ toSkeinModule k C := by
  apply ChainComplex.exists_homologyZeroIso_quotient (blobComplex k C)
    (fieldsEquivZero k C).symm (localRelations k C)
  have hd : ((blobComplex k C).d 1 0).hom = boundary k C 0 :=
    congrArg ModuleCat.Hom.hom (ChainComplex.of_d (fun m => ModuleCat.of k (Chains k C m))
      (fun m => ModuleCat.ofHom (boundary k C m)) 0)
  rw [hd]
  exact range_boundary_zero k C

end

end CatLib.BlobComplex.Circle
