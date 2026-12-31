/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:09:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ChartNormalizations

/-! # Clearing denominators on overlaps of normalized charts -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

variable {R k K I : Type} [CommRing R] [Field k] [Field K] [Algebra k K]
    {D S : Subring R} {d : Rˣ}

namespace Principal

variable (h : Principal D S d)
include h

theorem localization :
    let _ := (Subring.inclusion h.le).toAlgebra
    IsLocalization.Away (⟨d.val,h.mem⟩ : D) S := by
  let _ := (Subring.inclusion h.le).toAlgebra
  refine IsLocalization.Away.mk _ ?_ (fun x => ?_) (fun a b e => ?_)
  · exact IsUnit.of_mul_eq_one (⟨_,h.inv⟩ : S) (Subtype.ext d.val_inv)
  · obtain ⟨n,m⟩ := h.clear x x.2
    exact ⟨n,⟨_,m⟩,Subtype.ext (mul_comm x.val _)⟩
  exact ⟨0,by rw [Subring.inclusion_injective h.le e]⟩

end Principal

theorem Principal.integral {D S : Subring K} {d : Kˣ} (h : Principal D S d)
    {x : K} (int : IsIntegral S x) :
    ∃ n : ℕ, IsIntegral D (d.val ^ n * x) := by
  let _ := (Subring.inclusion h.le).toAlgebra
  have := h.localization
  have : IsScalarTower D S K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨⟨_,n,rfl⟩,a⟩ := int.exists_multiple_integral_of_isLocalization
    (Submonoid.powers (⟨d.val,h.mem⟩ : D)) x
  exact ⟨n,a⟩

theorem Principal.normalize {D S : Subring K} {d : Kˣ} (h : Principal D S d)
    {L : IntermediateField k K} (sub : S ≤ L.toSubring) :
    Principal (normRing D L) (normRing S L) d := by
  refine ⟨norm_le h.le,norm_base (h.le.trans sub) h.mem,norm_base sub h.inv,fun x hx => ?_⟩
  obtain ⟨n,a⟩ := h.integral hx.2
  exact ⟨n,L.mul_mem (pow_mem (show d.val ∈ L from sub (h.le h.mem)) n) hx.1,a⟩

variable (k) (w : I → Kˣ) (L : IntermediateField k K)

abbrev ring (k : Type) [Field k] [Algebra k K] (w : I → Kˣ) (i : I) : Subring K :=
  (affine k (values w) i).toSubring

variable {k}

def charts (w : I → Kˣ) (L : IntermediateField k K) (i : I) : Subring K :=
  normRing (ring k w i) L

def overlap (w : I → Kˣ) (L : IntermediateField k K) (i j : I) : Subring K :=
  normRing (ring k w i ⊔ ring k w j) L

variable (k)

theorem transition (i j : I) :
    Principal (ring k w i) (ring k w i ⊔ ring k w j) (w j / w i) := by
  have a : (w j / w i).val ∈ ring k w i := by
    rw [Units.val_div_eq_div_val]
    exact ratio _ _ _ _
  have b : ((w j / w i)⁻¹).val ∈ ring k w j := by
    rw [inv_div,Units.val_div_eq_div_val]
    exact ratio _ _ _ _
  refine ⟨le_sup_left,a,(show ring k w j ≤ ring k w i ⊔ ring k w j from le_sup_right) b,?_⟩
  change ring k w i ⊔ ring k w j ≤ powers _ _ a
  refine sup_le (fun _ h => ⟨0,by simpa⟩) ?_
  rw [ring,affine_eq]
  refine base_le (fun c => ⟨0,?_⟩) fun l => ⟨1,?_⟩
  · rw [pow_zero,one_mul]
    exact (affine k _ _).algebraMap_mem _
  rw [pow_one,← Units.val_mul,← Units.val_mul,← div_eq_inv_mul, mul_comm,
    div_mul_div_cancel,Units.val_div_eq_div_val]
  exact ratio _ _ _ _

theorem overlap_principal (base : ∀ i, ring k w i ≤ L.toSubring) (i j : I) :
    Principal (charts w L i) (overlap w L i j) (w j / w i) :=
  (transition k w i j).normalize (sup_le (base _) (base _))

variable {F : IntermediateField k K} [Algebra F L] [IsScalarTower F L K]
    [FiniteDimensional F L] [Algebra.IsSeparable F L]

theorem cover (norm : ∀ i, Normal (ring k w i) F) (le : F ≤ L) :
    Cover k (values w) (charts w L) (overlap w L) := by
  have base (i) : ring k w i ≤ L.toSubring := (norm i).le.trans (show F.toSubring ≤ _ from le)
  refine ⟨fun i => (w i).ne_zero,fun i => norm_base (base i),fun _ _ => norm_le le_sup_right,
    fun i j x hx => ?_,fun i => (norm i).finite⟩
  obtain ⟨n,t⟩ := (overlap_principal k w L base i j).clear x hx
  rw [Units.val_div_eq_div_val] at t
  exact ⟨n,t⟩

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
