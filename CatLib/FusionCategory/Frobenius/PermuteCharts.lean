/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:30:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WittArrangement

/-! # Reindexing the projective atlas -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

open Equiv

variable {E R k K : Type} [CommRing R] [Field k] [Field K] [Algebra k K]
    {c : E → Rˣ} {a : E → Kˣ} {L : IntermediateField k K} {s : Perm E}

def blocks (s : Perm E) : Perm (Block E) where
  toFun t := ⟨s '' t.val,t.2.image _⟩
  invFun t := ⟨s.symm '' t.val,t.2.image _⟩
  left_inv t := by apply Subtype.ext; exact s.symm_image_image _
  right_inv t := by apply Subtype.ext; exact s.image_symm_image _

def entries (s : Perm E) (t : Block E) : t.val ≃ (blocks s t).val :=
  Equiv.Set.image s _ s.injective

def choices (s : Perm E) : Perm (Choice E) := (blocks s).piCongr (entries s)

theorem choices_apply (s : Perm E) (i : Choice E) (t : Block E) :
    (choices s i (blocks s t)).val = s (i t).val := by
  rw [choices,piCongr_apply_apply]
  rfl

theorem map_ratio (φ : R →+* R) (h : ∀ b, φ (c b).val = (c (s b)).val) (u v : E) :
    φ (c u / c v).val = (c (s u) / c (s v)).val := by
  change (Units.map φ.toMonoidHom (_ / _)).val = _
  rw [map_div,show Units.map φ.toMonoidHom (c u) = c (s u) from Units.ext (h u),
    show Units.map φ.toMonoidHom (c v) = c (s v) from Units.ext (h v)]

variable [Fintype E]

theorem map_weight (φ : R →+* R) (h : ∀ b, φ (c b).val = (c (s b)).val) (i) :
    φ (weight c i).val = (weight c (choices s i)).val := by
  change (Units.map φ.toMonoidHom _).val = _
  unfold weight
  rw [map_inv,map_prod]
  congr 2
  apply Fintype.prod_equiv (blocks s)
  intro t
  rw [choices_apply]
  exact Units.ext (h _)

theorem ring_maps (g : Gal(K/k)) (h : ∀ d, g (a d).val = (a (s d)).val) (i) :
    ring k (weight a) i ≤ (ring k (weight a) (choices s i)).comap g.toRingHom := by
  rw [ring,ring,affine_eq,affine_eq]
  apply generates
  · intro b
    apply (Subring.mem_comap).mpr
    change g (algebraMap k K _) ∈ _
    rw [g.commutes]
    exact base_scalar _ _ _ _
  intro t d m
  apply (Subring.mem_comap).mpr
  rw [map_ratio _ h,← choices_apply]
  exact chart _ _ _ _ _ (mem_image_of_mem s m)

theorem chart_maps (g : Gal(K/k)) (h : ∀ d, g (a d).val = (a (s d)).val)
    (st : ∀ x ∈ L, g x ∈ L) (i) :
    charts (weight a) L i ≤ (charts (weight a) L (choices s i)).comap g.toRingHom := by
  let u : ring k (weight a) i →+* ring k (weight a) (choices s i) :=
    (g.toRingHom.comp (ring k _ i).subtype).codRestrict _ (fun x => ring_maps g h _ x.2)
  exact fun x m => ⟨st _ m.1,IsIntegral.map_of_comp_eq u g.toRingHom rfl m.2⟩

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
