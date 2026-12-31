/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 20:03:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiniteSemisimple
public import CatLib.RepresentationTheory.Chevalley

/-! # Adjoining a central generator with periodic image -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]

/-- A finite central change of the image preserves semisimplicity, even
if neither the source nor its image is finite. -/
theorem adjoin_central (ρ : Representation ℂ G V) (i : H →* G) (z : G)
    (gen : ∀ U : Subgroup G, (∀ h, i h ∈ U) → z ∈ U → ⊤ ≤ U)
    (cen : ∀ g, Commute z g) (period : ∃ n : ℕ, 0 < n ∧ ρ (z^n) = 1)
    (ss : Representation.IsSemisimpleRepresentation (ρ.comp i)) :
    ρ.IsSemisimpleRepresentation := by
  let T := ρ.toHomUnits
  let J := Subgroup.zpowers (T z)
  have fin : IsOfFinOrder (T z) := by
    obtain ⟨n,hn,e⟩ := period
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by rw [← map_pow]; exact Units.ext e⟩
  let : Finite J := fin.finite_zpowers
  have cent (u : J) (g : G) : Commute u.val (T g) := by
    obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp u.property
    rw [← hk]
    exact ((cen g).map T).zpow_left _
  let f : H × J →* (Module.End ℂ V)ˣ := {
    toFun x := T (i x.1) * x.2.val
    map_one' := by simp
    map_mul' x y := by
      simp only [Prod.fst_mul,Prod.snd_mul,map_mul,Subgroup.coe_mul]
      exact (cent x.2 (i y.1)).symm.mul_mul_mul_comm _ _ }
  let σ : Representation ℂ (H × J) V := (Units.coeHom _).comp f
  have hi (a : H) : f (a,1) = T (i a) := mul_one _
  have he : σ.comp (MonoidHom.inl H J) = ρ.comp i :=
    MonoidHom.ext fun h => congrArg Units.val (hi h)
  have good : σ.IsSemisimpleRepresentation := by
    refine Boundary.finite_semisimple (MonoidHom.snd H J) (MonoidHom.inl H J) ?_ (he.symm ▸ ss)
    rintro ⟨a,b⟩ h
    change b = 1 at h
    exact ⟨a,by rw [h]; rfl⟩
  refine (RepresentationTheory.semisimple_iff_of_span_eq ρ σ ?_).mpr good
  apply congrArg (Submodule.span ℂ)
  ext x
  constructor
  · rintro ⟨g,rfl⟩
    have le : ⊤ ≤ f.range.comap T := by
      refine gen _ (fun a => ⟨(a,1),hi a⟩) ?_
      refine ⟨(1,⟨T z,Subgroup.mem_zpowers _⟩),?_⟩
      change T (i 1) * T z = T z
      rw [map_one,map_one,one_mul]
    obtain ⟨a,ha⟩ := le (Subgroup.mem_top g)
    exact ⟨a,congrArg Units.val ha⟩
  rintro ⟨⟨a,u⟩,rfl⟩
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp u.property
  refine ⟨i a * z ^ k,congrArg Units.val (show T (i a * z ^ k) = f (a,u) from ?_)⟩
  rw [map_mul,map_zpow,hk]
  rfl

end CatLib.Frobenius.Growth
