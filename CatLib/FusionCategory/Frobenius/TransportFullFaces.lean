/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:24:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FullFaceMeridians

/-! # Transport of a whole ordered face by one conjugation -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000


namespace Association

open ArtinBraid Disk.Cuts Sphere Blocks External
variable {n r ℓ p i j : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {f : FreePair}
    {D : Pencil.Chart first (GroupOf r n)} {σ : GroupOf r n →ₜ* GroupOf r n}
    {ρ : Representation ℂ (GroupOf r n) V} {τ : Representation ℂ (Ordered r n) V}

local notation "Γ" => GroupOf r n
local notation "ι" => External.Companion.incl (Ordered r n)

/-- Naturality under a change of marking up to an inner automorphism. -/
def NaturalReorders (σ : Γ →ₜ* Γ) : Prop :=
  ∀ a : GroupOn n, ∃ (R : Γ →ₜ* Γ) (x : Γ),
    (∀ g, R (ι g) = ι (reorder r a g)) ∧ ∀ g, x * σ (R g) = R (σ g) * x

theorem Testing.transport_faces (t : Testing κ p r n D f σ) (h : NaturalReorders σ)
    (u : Face n) :
    ∃ g : Γ, ∀ L : Subgroup Γ, IsClosed (L : Set Γ) →
      u.branch r ≤ L.comap ι → ∀ y ∈ u.branch r, g * σ (ι y) * g⁻¹ ∈ L := by
  obtain ⟨R,x,e,z⟩ := h u.braid
  obtain ⟨a,b⟩ := face_bounds u
  let P := split (ordered r n) f 0 (n-u.j) (n-u.i)
  let g := R P * x
  refine ⟨g,fun L cl le => ?_⟩
  let q : Ordered r n →* Γ :=
    (MulAut.conj g).toMonoidHom.comp (σ.toMonoidHom.comp ι)
  change u.branch r ≤ L.comap q
  apply (branch_le_iff _).mpr
  have mem (i j) (ij : i < j) (jn : j ≤ n-1) (k : Kept (n-u.j) (n-u.i) i j) :
      R ((ordered r n).t i j) ∈ L := by
    rw [ordered_t,e]
    exact (branch_le_iff u).mp le i j ij jn k
  intro i j ij jn k
  obtain ⟨v,m,w⟩ := t.coherent.cut_frame a b (by omega) ij jn k
    (K := L.comap R.toMonoidHom) (cl.preimage R.continuous) mem
  let T := (ordered r n).t i j
  have d : v * P * σ T = T * (v * P) := w.moves t ij.le (by omega)
  have c : R v * g * σ (R T) = R T * (R v * g) := by
    change R v * (R P * x) * σ (R T) = R T * (R v * (R P * x))
    rw [← mul_assoc,← map_mul,mul_assoc,z,← mul_assoc,← map_mul,d,map_mul,map_mul]
    simp only [mul_assoc]
  have eq : g * σ (R T) * g⁻¹ = (R v)⁻¹ * R T * R v := by
    calc
      _ = (R v)⁻¹ * (R v * g * σ (R T)) * g⁻¹ := by group
      _ = _ := by rw [c]; group
  change g * σ (ι (reorder r u.braid (meridian r n i j))) * g⁻¹ ∈ L
  rw [← e,← ordered_t,eq]
  exact L.mul_mem (L.mul_mem (L.inv_mem m) (mem i j ij jn k)) m

end Association

end CatLib.Frobenius.Growth
