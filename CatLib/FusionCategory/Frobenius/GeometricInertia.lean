/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 04:45:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AffineDegree

/-! # Lifting inertia actions from a valued field

Fix a point of the normalization and a subgroup of the absolute
Galois group of the parameter field. The geometric elements lifting
its action form a closed subgroup when the original subgroup is closed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace NormalExtension
open Set

variable {R k K L : Type} [CommRing R] [Field k] [Finite k]
  {P : NormalExtension R} [Field K] [Field L] [Algebra K L]
  (C : Constants P k) (y : P.S →+* L) (I : Subgroup Gal(L/K))

def lifts : Subgroup C.degree.ker where
  carrier := {b | ∃ g ∈ I, ∀ s, y (b.val • s) = g (y s)}
  one_mem' := ⟨1,I.one_mem,fun s => by rw [Subgroup.coe_one,one_smul]; rfl⟩
  mul_mem' := by
    rintro b c ⟨g,hg,e⟩ ⟨f,hf,k⟩
    exact ⟨g*f,I.mul_mem hg hf,fun s => by rw [Subgroup.coe_mul,mul_smul,e,k]; rfl⟩
  inv_mem' := by
    rintro b ⟨g,hg,e⟩
    refine ⟨g⁻¹,I.inv_mem hg,fun s => g.injective ?_⟩
    rw [← e,Subgroup.coe_inv,smul_inv_smul,← AlgEquiv.mul_apply,mul_inv_cancel]
    rfl

theorem closed_lifts [Algebra.IsIntegral K L] [CompactSpace Gal(L/K)]
    (cl : IsClosed (I : Set Gal(L/K))) :
    IsClosed (lifts C y I : Set C.degree.ker) := by
  let T := {a : Gal(L/K) × C.degree.ker | ∀ s, y (a.2.val • s) = a.1 (y s)}
  have e : (lifts C y I : Set C.degree.ker) = Prod.snd '' ((Prod.fst ⁻¹' (I : Set _)) ∩ T) := by
    ext b
    constructor
    · rintro ⟨g,hg,h⟩
      exact ⟨(g,b),⟨hg,h⟩,rfl⟩
    rintro ⟨⟨g,a⟩,⟨hg,h⟩,rfl⟩
    exact ⟨g,hg,h⟩
  rw [e]
  apply isClosedMap_snd_of_compactSpace
  apply (cl.preimage continuous_fst).inter
  unfold T
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro s
  have u := ((P.locally s).comp_continuous
    (continuous_subtype_val.comp (continuous_snd (X := Gal(L/K))
      (Y := C.degree.ker)))).comp y
  have v := (generic_locally_constant (K := K) (y s)).comp_continuous
    (continuous_fst (Y := C.degree.ker))
  have t := ((u.prodMk v).comp fun z => z.1 - z.2).isClosed_fiber 0
  simpa only [Function.comp_def,sub_eq_zero] using t

theorem compact_lifts [Algebra.IsIntegral K L] [CompactSpace Gal(L/K)]
    (cl : IsClosed (I : Set Gal(L/K))) :
    IsCompact (lifts C y I : Set C.degree.ker) := by
  have h : IsClosed (C.degree.ker : Set P.G) := isClosed_singleton.preimage C.continuous_degree
  have : CompactSpace C.degree.ker := isCompact_iff_compactSpace.mp h.isCompact
  exact (closed_lifts C y I cl).isCompact

theorem lift_inertia {D : R} {x : R →+* K} (nz : x D ≠ 0)
    (above : ∀ r, y (algebraMap R _ r) = algebraMap K L (x r))
    (v : ValuationSubring L) {g : Gal(L/K)} (pres : ∀ z, g z ∈ v ↔ z ∈ v)
    (res : ∀ z ∈ v, v.valuation (g z - z) < 1) :
    ∃ b : C.degree.ker, ∀ s, y (b.val • s) = g (y s) := by
  obtain ⟨b,hb⟩ := P.transitive (g.toRingEquiv.toRingHom.comp y) y fun r => by
    change g (y (algebraMap R _ r)) = y (algebraMap R _ r)
    rw [above,g.commutes]
  have n : y (algebraMap R _ D) ≠ 0 := by
    rw [above]
    exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr nz
  exact ⟨⟨b,C.valuation_inertia b (D := D) ⟨L,inferInstance,y,v,g.toRingEquiv,n,pres,res,hb⟩⟩,hb⟩

end NormalExtension
end CatLib.Frobenius.External.Companion.Affine
