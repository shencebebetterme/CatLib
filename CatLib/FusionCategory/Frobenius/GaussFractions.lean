/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 13:43:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PrimitiveGauss

/-! # The valuation ring of a rational field and its residue units -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed

open IsLocalRing MvPolynomial
variable {J k N : Type} [Field k] [Field N] [Algebra k N]
    {V : ValuationSubring k} {W : ValuationSubring N} {z : J → N}

namespace Gauss

variable (h : Gauss V W z)
include h

theorem small_const (x : V) : W.valuation (scalar V N x) < 1 ↔ residue V x = 0 :=
  (h.on_coeff x).trans (residue_eq_zero_iff _).symm

theorem unit_const {x : V} (m : residue V x ≠ 0) : W.valuation (scalar V N x) = 1 :=
  ((W.valuation_le_one_iff _).mpr (h.spec _)).eq_of_not_lt fun a => m ((h.small_const _).mp a)

theorem characteristic {p : ℕ} [Fact p.Prime] [CharP (ResidueField V) p] :
    CharP (ResidueField W) p := by
  apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
  rw [← map_natCast (residue W),residue_eq_zero_iff,W.valuation_lt_one_iff]
  have v := (h.small_const (p:V)).mpr (by rw [map_natCast,CharP.cast_eq_zero])
  change W.valuation (W.subtype (p:W)) < 1
  rw [map_natCast]
  rwa [map_natCast] at v

theorem constants {G : Type} [Group G] {ρ : G →* RingAut N}
    [Infinite (ResidueField V)] (fixed : ∀ a : k, algebraMap k N a ∈ invariants ρ) :
    ManyUnits ρ W := by
  choose t e using (residue_surjective : Surjective (residue V))
  let s (c : ResidueField V) := scalar V N (t c)
  have i : Injective s := ((algebraMap k N).injective.comp
    (show Injective V.subtype from Subtype.val_injective)).comp (LeftInverse.injective e)
  have inf : (({0} : Set (ResidueField V))ᶜ).Infinite := (finite_singleton _).infinite_compl
  refine ⟨_,inf.image i.injOn,image_subset_iff.mpr (fun c _ => fixed (t c).val),
    forall_mem_image.mpr (fun c hc => h.unit_const (by rw [e]; exact hc)),?_⟩
  rintro _ ⟨a,_,rfl⟩ _ ⟨b,_,rfl⟩ ne
  unfold s
  rw [← map_sub]
  exact h.unit_const (by rw [map_sub,e,e,sub_ne_zero]; exact fun eq => ne (congrArg s eq))

theorem fraction {x : N} (hx : x ∈ IntermediateField.adjoin k (range z)) (m : x ∈ W) :
    ∃ a b : MvPolynomial J V, W.valuation (atVars V z b) = 1 ∧
      x * atVars V z b = atVars V z a := by
  obtain ⟨u,v,rfl⟩ := (IntermediateField.mem_adjoin_range_iff k z x).mp hx
  by_cases e : v = 0
  · exact ⟨0,1,by simp,by simp [e]⟩
  obtain ⟨c,b,nc,r,t⟩ := h.scaled e
  have n := W.valuation.pos_iff.mp (show 0 < W.valuation (atVars V z b) by rw [t]; exact zero_lt_one)
  let a := C c⁻¹ * u
  have w : aeval z u / aeval z v * atVars V z b = aeval z a := by
    unfold a
    rw [r,map_mul,aeval_C,map_inv₀,div_mul_eq_div_div,
      div_mul_cancel₀ _ n,div_eq_inv_mul]
  obtain ⟨d,ed⟩ := h.polynomial (show aeval z a ∈ W by
    rw [← w]; exact W.toSubring.mul_mem m (h.integral b))
  exact ⟨d,b,t,by rw [w,← ed,evaluate_map]⟩

end Gauss

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
