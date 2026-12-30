/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 18:34:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdicFamily
public import CatLib.FusionCategory.Frobenius.ProfiniteExtension
public import CatLib.FusionCategory.Frobenius.TwistQuotient

/-! # Profinite completion with the local power relations

Impose the powers before completing. All the geometric representations
needed for counting then extend to the very same profinite group at a
single auxiliary prime.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module TwistQuotient

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

abbrev powerGroup (S : Set G) (r : ℕ) := G ⧸ relations S (fun _ => r)

abbrev geometric (S : Set G) (r : ℕ) := completion (powerGroup S r)

def project (S : Set G) (r : ℕ) : G →* geometric S r :=
  (incl _).comp (QuotientGroup.mk' _)

theorem project_dense (S : Set G) (r : ℕ) : DenseRange (project S r) := by
  intro x
  apply (closure_mono _ (incl_dense (powerGroup S r) x))
  rintro _ ⟨q,rfl⟩
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨g,rfl⟩

theorem project_power (S : Set G) (r : ℕ) {g : G} (hg : g ∈ S) :
    project S r (g^r) = 1 := by
  have e : ((g^r : G) : powerGroup S r) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨g,hg,rfl⟩)
  change incl _ ((g^r : G) : powerGroup S r) = 1
  rw [e,map_one]

variable {p : ℕ} [Fact p.Prime] {S : Set G} {r : ℕ}

theorem extend_project [Group.FG G] [FiniteDimensional ℂ V] (κ : ℂ ≃+* PadicAlgCl p)
    (σ : Representation ℂ G V) (h : ∀ g ∈ S, σ (g^r) = 1)
    (b : PlaceBounded κ.toRingHom σ) :
    ∃ τ : Representation ℂ (geometric S r) V, ContinuousAtPlace κ.toRingHom τ ∧
      pull τ (project S r) = σ := by
  have ker : relations S (fun _ => r) ≤ σ.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨g,hg,rfl⟩
    exact h g hg
  let α : Representation ℂ (powerGroup S r) V := QuotientGroup.lift _ σ ker
  have ba : PlaceBounded κ.toRingHom α := by
    intro f
    obtain ⟨C,hC⟩ := b f
    refine ⟨C,fun q => ?_⟩
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
    exact hC g
  obtain ⟨τ,c,e⟩ := extend_bounded κ α ba
  exact ⟨τ,c,congrArg (fun a => pull a (QuotientGroup.mk' _)) e⟩

theorem GoodPrime.geometric_extension [Group.FG G] [FiniteDimensional ℂ V]
    (good : GoodPrime V S r p) (κ : ℂ ≃+* PadicAlgCl p)
    {σ : Representation ℂ G V} (h : Admissible S r σ) :
    ∃ τ : Representation ℂ (geometric S r) V, ContinuousAtPlace κ.toRingHom τ ∧
      pull τ (project S r) = σ := by
  have := h.irr
  exact extend_project κ σ h.power (bounded_of_trace σ ⟨1,good κ σ h⟩)

end CatLib.Frobenius.External.Companion
