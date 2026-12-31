/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 13:45:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FixedExtensions

/-! # Recovering the fixed field from an invariant ring of functions -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed

open IntermediateField
variable {G N k : Type} [Group G] [Field N] [Field k] [Algebra k N]
    {ρ : G →* RingAut N} {F E : IntermediateField k N}

variable {T : Type} [CommRing T] {j : T →+* N}

def Fractions (j : T →+* N) : Prop :=
  ∀ x : N, ∃ a b : T, j b ≠ 0 ∧ x * j b = j a

theorem Fractions.fixed [Finite G] (fr : Fractions j) {σ : G →* RingAut T}
    (equiv : ∀ g x, ρ g (j x) = j (σ g x))
    (inj : Injective j) {x : N} (hx : x ∈ invariants ρ) :
    ∃ a ∈ invariants σ, ∃ b ∈ invariants σ, j b ≠ 0 ∧ x * j b = j a := by
  let _ := Fintype.ofFinite G
  obtain ⟨a,b,ne,h⟩ := fr x
  let t := ∏ g, σ g b
  have fix : t ∈ invariants σ := by
    intro u
    unfold t
    rw [map_prod]
    apply Fintype.prod_equiv (Equiv.mulLeft u)
    intro g
    rw [← RingAut.mul_apply,← map_mul]; rfl
  have nz : j t ≠ 0 := by
    unfold t
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun g _ => by
      rw [← equiv]; exact (map_ne_zero_iff _ (ρ g).injective).mpr ne
  obtain ⟨w,hw⟩ : b ∣ t := by
    simpa using (Finset.dvd_prod_of_mem (fun g => σ g b) (Finset.mem_univ (1 : G)))
  have eq : x * j t = j (a*w) := by rw [hw,map_mul,map_mul,← mul_assoc,h]
  refine ⟨_,fun g => inj ?_,_,fix,nz,eq⟩
  rw [← equiv,← eq,map_mul,hx g,equiv,fix g]

theorem Fractions.over [Finite G] (fr : Fractions j) {σ : G →* RingAut T}
    (equiv : ∀ g x, ρ g (j x) = j (σ g x)) (inj : Injective j) (faithful : Injective ρ)
    (m : ∀ a ∈ invariants σ, j a ∈ F) (l : ∀ x ∈ F, x ∈ invariants ρ) : Over ρ F := by
  refine ⟨faithful,fun x => ⟨fun hx => ?_,l x⟩⟩
  obtain ⟨a,ha,b,hb,ne,e⟩ := fr.fixed equiv inj hx
  rw [(eq_div_iff ne).mpr e]
  exact F.div_mem (m _ ha) (m _ hb)

theorem fractions [IsDomain T] [Algebra T N] [IsFractionRing T N] :
    Fractions (algebraMap T N) := by
  intro x
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective T x
  have e := (map_ne_zero_iff _ (IsFractionRing.injective T N)).mpr (nonZeroDivisors.ne_zero hb)
  exact ⟨a,b,e,div_mul_cancel₀ _ e⟩

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
