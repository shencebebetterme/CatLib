/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 15:07:33 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MixedPurity

/-! # Gauss valuations and independent residue coordinates -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed

open IsLocalRing MvPolynomial
variable {J k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W : ValuationSubring N} {z : J → N} {ρ : G →* RingAut N}

variable {m : ℕ}

theorem adjoin_generators {a : J → N} :
    let F := fixedField k a
    let y : J → F := fun j => ⟨_,IntermediateField.subset_adjoin k _ (mem_range_self j)⟩
    Algebra.IsAlgebraic (fixedField k y) F := by
  intro F y
  have h : fixedField k y = ⊤ := by
    apply IntermediateField.map_injective F.val
    have eq : F.val '' range y = range a := by rw [← Set.range_comp]; rfl
    rw [fixedField,IntermediateField.adjoin_map,eq]
    apply le_antisymm
    · exact fun x hx => ⟨⟨x,hx⟩,by simp,rfl⟩
    rintro _ ⟨x,_,rfl⟩
    exact x.2
  exact ⟨fun x => by
    let t : fixedField k y := ⟨x,by rw [h]; simp⟩
    exact isAlgebraic_algebraMap (x := t)⟩

def atResidue {z : J → N} (w : ∀ i, z i ∈ W) (i : J) := residue W ⟨_,w i⟩

structure Above (V : ValuationSubring k) (W : ValuationSubring N) : Prop where
  mem : ∀ x, scalar V N x ∈ W
  small : ∀ x, W.valuation (scalar V N x) < 1 ↔ residue V x = 0

theorem Gauss.above (r : Gauss V W z) : Above V W := ⟨r.spec,r.small_const⟩

namespace Above
variable (a : Above V W)

def i : V →+* W := (scalar V N).codRestrict W.toSubring a.mem

theorem local_map : IsLocalHom a.i := by
  refine ⟨fun x hx => (residue_ne_zero_iff_isUnit _).mp (fun z => ?_)⟩
  have h := (residue_ne_zero_iff_isUnit _).mpr hx
  exact h ((residue_eq_zero_iff _).mpr ((W.valuation_lt_one_iff _).mpr ((a.small x).mpr z)))

def embed : ResidueField V →+* ResidueField W :=
  have := a.local_map
  ResidueField.map a.i

theorem embed_spec (x : V) : a.embed (residue V x) = residue W (a.i x) :=
  have := a.local_map
  ResidueField.map_residue a.i x

variable (w : ∀ i, z i ∈ W)

def values (w : ∀ i, z i ∈ W) : MvPolynomial J V →+* W :=
  eval₂Hom a.i (fun i => ⟨_,w i⟩)

theorem val (b) : W.subtype (a.values w b) = atVars V z b := by
  induction b using MvPolynomial.induction_on with
  | C c => rw [values,eval₂Hom_C,atVars,eval₂Hom_C]; rfl
  | add u v h t => rw [map_add,map_add,h,t,map_add]
  | mul_X u i h => rw [map_mul,map_mul,h,map_mul,values,eval₂Hom_X',atVars,eval₂Hom_X']; rfl

theorem reduced (b) :
    let _ := a.embed.toAlgebra
    residue W (a.values w b) = aeval (atResidue w) (MvPolynomial.map (residue V) b) := by
  intro _
  induction b using MvPolynomial.induction_on with
  | C c =>
    rw [values,eval₂Hom_C,map_C,aeval_C]
    exact (a.embed_spec c).symm
  | add u v h t => rw [map_add,map_add,h,t,map_add,map_add]
  | mul_X u i h =>
    rw [map_mul,map_mul,h,map_mul,map_mul,values,eval₂Hom_X',map_X,aeval_X]; rfl

theorem gauss_iff :
    let _ := a.embed.toAlgebra
    Gauss V W z ↔ AlgebraicIndependent (ResidueField V) (atResidue w) := by
  let _ := a.embed.toAlgebra
  have iff (b) : W.valuation (atVars V z b) < 1 ↔
      aeval (atResidue w) (MvPolynomial.map (residue V) b) = 0 := by
    rw [← a.reduced,← a.val,residue_eq_zero_iff,W.valuation_lt_one_iff]; rfl
  intro _
  constructor
  · intro r
    change Injective (aeval (R := ResidueField V) (atResidue w))
    rw [RingHom.injective_iff_ker_eq_bot]
    refine le_bot_iff.mp fun b e => ?_
    obtain ⟨b,rfl⟩ := MvPolynomial.map_surjective (residue V) residue_surjective b
    exact (r.small _).mp ((iff b).mpr e)
  intro ind
  refine ⟨fun f => by rw [← a.val w]; exact (a.values w f).2,fun b => ?_⟩
  exact (iff b).trans (map_eq_zero_iff _ ind)

end Above

theorem Gauss.roots (r : Gauss V W (z ^ m)) (p : 0 < m) : Gauss V W z := by
  have w (i) : z i ∈ W := by
    rw [← W.valuation_le_one_iff,← pow_le_one_iff_of_nonneg zero_le p.ne',← map_pow]
    exact (W.valuation_le_one_iff _).mpr (r.vars i)
  let _ := r.above.embed.toAlgebra
  apply (r.above.gauss_iff w).mpr
  apply roots_independent p
  have e : atResidue w ^ m = atResidue r.vars := by
    funext i
    rw [Pi.pow_apply,atResidue,← map_pow]
    rfl
  rw [e]
  exact (r.above.gauss_iff r.vars).mp r

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
