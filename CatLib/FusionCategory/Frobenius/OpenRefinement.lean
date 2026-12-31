/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 15:10:01 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.VerticalRefinement
public import CatLib.FusionCategory.Frobenius.RootPieces

/-! # Separation over divisors in the configuration open -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Diagonal

open MvPolynomial Submodule

variable {n : ℕ} {k K R S : Type} [Field k] [Field K] [Algebra k K]
    [CommRing R] [CommRing S] {x : Fin n → K}

open CatLib.PlaneConfiguration PathGeometry Travel Topology
open ColoredBraid Sphere
variable {m : ℕ} {B G : Type} [CommRing B] [Group G]
    {e : B →+* R} {v : Fin n → R} {ρ : G →* RingAut R} {O S' : Subring R} [Algebra B ℂ]
    {H : Subgroup (Equiv.Perm (Fin n))} {J : Subgroup (RingAut S')}
    {P : Realized m e v ρ O S'} (A : Labels P H J)
variable {ι : Type*} {D : Type} [Group D] {w : Fin n → ι} [IsDomain R]
    {p : ℕ} {lab : Labels P (colorPerm w) J} {pos : 0 < m}
    {f : stabilizer w →* D}

namespace Refinement

variable (M : Refinement p lab pos f)

open Mixed
variable {M} {N : Type} [Field N] [Algebra ℂ N] {W : ValuationSubring N}

namespace FieldData
variable (F : FieldData M N)
    (sc : ∀ c, algebraMap ℂ N c ∈ W)
    (unit : ∀ b, W.valuation (form F.z b) = 1)
include sc unit

theorem at_base (a : baseFunctions M.base) :
    F.j (Subring.inclusion (sub_functions M.base) a) ∈ W := by
  let h := coordinates M.base F.positive M.ordered_cover.surjective
  let j := F.j.comp (Subring.inclusion (sub_functions M.base))
  have val (b) : j (h.map b) = aeval F.z b :=
    F.coord.polynomial b _ rfl F.positive M.ordered_cover.surjective
  have hz (i) : F.z i ∈ W := by
    have e : form F.z (some none) ∈ W := (W.valuation_le_one_iff _).mp (unit _).le
    have r (k) : F.z i - F.z k ∈ W := by
      by_cases q : i = k
      · rw [q,sub_self]; exact W.zero_mem
      exact (W.valuation_le_one_iff _).mp (unit (some (some ⟨(i,k),q⟩))).le
    have t : (n : N) * F.z i ∈ W := by
      rw [recover]; exact W.toSubring.add_mem e (W.toSubring.sum_mem fun k _ => r k)
    have u := W.toSubring.mul_mem (sc (n:ℂ)⁻¹) t
    have : CharZero N := charZero_of_injective_algebraMap (algebraMap ℂ N).injective
    rwa [map_inv₀,map_natCast,← mul_assoc,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr F.positive.ne'),
      one_mul] at u
  obtain ⟨s,b,e⟩ := h.frac a
  have eq := congrArg j e
  rw [map_mul,map_pow,val,val] at eq
  have e' : W.valuation (aeval F.z (product n ℂ)) = 1 := by
    change W.valuation (eval₂Hom (algebraMap ℂ N) F.z (product n ℂ)) = 1
    rw [product_eval,map_prod]; exact Finset.prod_eq_one fun _ _ => unit _
  have w := (W.valuation_le_one_iff _).mpr
    (show aeval F.z b ∈ W from poly_le (D := W.toSubring) sc hz ⟨b,rfl⟩)
  rw [← eq,map_mul,map_pow,e',one_pow,mul_one] at w
  exact (W.valuation_le_one_iff _).mp w

theorem at_function (a : functions M.base) : F.j a ∈ W := by
  let l := Subring.inclusion (sub_functions M.base)
  have i : l.IsIntegralElem a :=
    RingHom.IsIntegralElem.of_map (g := (functions M.base).subtype)
      (functions M.base).subtype_injective (show IsIntegral (baseFunctions M.base) a.val from a.2)
  let j := (F.j.comp l).codRestrict W.toSubring (F.at_base sc unit)
  have t : IsIntegral W (F.j a) :=
    RingHom.IsIntegralElem.of_comp (f := j) (g := W.subtype) (i.map F.j)
  obtain ⟨b,e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral t
  exact e ▸ b.2

theorem open_distinct : Distinct F.orderedAction W := by
  intro g h
  let ψ := (IsLocalRing.residue W).comp (F.j.codRestrict W.toSubring (F.at_function sc unit))
  let _ := scalarTower P.params P.layer.le
  apply Subtype.ext
  apply F.faithful
  ext1 x
  obtain ⟨a,b,n,e⟩ := F.coord.fractions x
  have fix : (regular_stable M.ordered_cover).action g = 1 := by
    apply congrArg Subtype.val (F.model.free M.ordered_cover _ ψ
      ((regular_stable M.ordered_cover).action.rangeRestrict g) _)
    intro a
    rw [RingHom.comp_apply,RingHom.comp_apply,← sub_eq_zero,← map_sub,
      IsLocalRing.residue_eq_zero_iff,W.valuation_lt_one_iff]
    change W.valuation (F.j (M.stable.action g.val a) - F.j a) < 1
    rw [← F.equiv]
    apply h
    exact bounded_iff.mpr fun k => by
      change F.φ k.val _ ∈ W
      rw [F.equiv]
      exact F.at_function sc unit _
  have same (t : functions M.base) : F.φ g.val (F.j t) = F.j t := by
    rw [F.equiv,show M.stable.action g.val t = t from RingEquiv.congr_fun fix t]
  rw [Subgroup.coe_one,map_one,RingAut.one_apply]
  apply mul_right_cancel₀ n
  rw [← same b,← map_mul,same b,e,same]

end FieldData

end Refinement

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
