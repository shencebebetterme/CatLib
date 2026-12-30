/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 18:37:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ProfiniteRigidity

/-! # Admissible representations of the completed power quotient

Irreducibility and finite determinant can be read off on a dense subgroup.
Continuous rigidity is invariant under continuous automorphisms. These
facts put all Frobenius translates back into the finite character set.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module Set

variable {G P V : Type} [Group G] [Group P] [TopologicalSpace P]
  [AddCommGroup V] [Module ℂ V] {L : Type} [NormedField L]
  {κ : ℂ →+* L} {S : Set G} {r : ℕ} {σ : Representation ℂ P V} {s : G →* P}

omit [TopologicalSpace P] in
theorem irreducible_of_pull (s : G →* P) (h : (pull σ s).IsIrreducible) :
    σ.IsIrreducible := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) (pull σ s).asModule
  refine (isSimpleOrder_iff _).mpr ⟨⟨⊥,⊤,fun e =>
    (bot_ne_top (α := Submodule ℂ V)) (congrArg Subrepresentation.toSubmodule e)⟩,?_⟩
  intro U
  let T : Subrepresentation (pull σ s) :=
    ⟨U.toSubmodule,fun g v hv => U.apply_mem_toSubmodule (s g) hv⟩
  rcases eq_bot_or_eq_top T with e|e
  · exact .inl (SetLike.ext fun v => show v ∈ T ↔ v ∈ (⊥ : Subrepresentation (pull σ s))
      from by rw [e])
  · exact .inr (SetLike.ext fun v => show v ∈ T ↔ v ∈ (⊤ : Subrepresentation (pull σ s))
      from by rw [e])

theorem irreducible_pull_dense (c : PlaceContinuous κ σ) (d : DenseRange s)
    (h : σ.IsIrreducible) : (pull σ s).IsIrreducible := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ P) σ.asModule
  refine (isSimpleOrder_iff _).mpr ⟨⟨⊥,⊤,fun e =>
    (bot_ne_top (α := Submodule ℂ V)) (congrArg Subrepresentation.toSubmodule e)⟩,?_⟩
  intro T
  have inv (a : P) (v : V) (hv : v ∈ T.toSubmodule) : σ a v ∈ T.toSubmodule := by
    let Q := T.toSubmodule.mkQ
    apply (Submodule.Quotient.mk_eq_zero _).mp
    exact ((c.map (LinearMap.applyₗ v)).map Q).dense_ext (.const 0) d
      (fun g => (Submodule.Quotient.mk_eq_zero _).mpr (T.apply_mem_toSubmodule g hv)) a
  let U : Subrepresentation σ := ⟨T.toSubmodule,fun a v hv => inv a v hv⟩
  rcases eq_bot_or_eq_top U with e|e
  · exact .inl (SetLike.ext fun v => show v ∈ U ↔ v ∈ (⊥ : Subrepresentation σ)
      from by rw [e])
  · exact .inr (SetLike.ext fun v => show v ∈ U ↔ v ∈ (⊤ : Subrepresentation σ)
      from by rw [e])

omit [TopologicalSpace P] in
theorem pull_linHom (σ : Representation ℂ P V) (s : G →* P) :
    (pull σ s).linHom (pull σ s) = pull (σ.linHom σ) s := by
  refine MonoidHom.ext fun g => LinearMap.ext fun T => ?_
  change σ (s g) ∘ₗ T ∘ₗ σ (s g⁻¹) = σ (s g) ∘ₗ T ∘ₗ σ (s g)⁻¹
  rw [map_inv]

omit [TopologicalSpace P] in
theorem determinantFinite.pull (h : determinantFinite σ) (s : G →* P) :
    determinantFinite (Companion.pull σ s) :=
  h.subset fun _ ⟨g,hg⟩ => ⟨s g,hg⟩

variable [FiniteDimensional ℂ V]

omit [Group P] in
theorem PlaceContinuous.det {u : P → End ℂ V} (c : PlaceContinuous κ u) :
    Continuous fun a => κ (LinearMap.det (u a)) := by
  let B := Module.finBasis ℂ V
  simp_rw [← LinearMap.det_toMatrix B, RingHom.map_det]
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  change Continuous fun a => κ (LinearMap.toMatrix B B (u a) i j)
  simp_rw [LinearMap.toMatrix_apply]
  exact c (entry B (i,j))

theorem det_of_pull_dense (c : PlaceContinuous κ σ) (d : DenseRange s)
    (h : determinantFinite (pull σ s)) : determinantFinite σ := by
  apply h.subset
  rintro _ ⟨a,rfl⟩
  have e := closure_minimal (s := range s)
    (t := (fun x => κ (LinearMap.det (σ x))) ⁻¹'
      (κ '' range fun g => LinearMap.det (pull σ s g)))
    (by rintro _ ⟨g,rfl⟩; exact ⟨_,⟨g,rfl⟩,rfl⟩)
    ((h.image κ).isClosed.preimage c.det) (d a)
  obtain ⟨y,hy,ey⟩ := e
  obtain ⟨g,hg⟩ := hy
  exact ⟨g,hg.trans (κ.injective ey)⟩

/-- Conditions on the geometric profinite group, independent of the
choice of its dense subgroup. -/
structure Geometric (κ : ℂ →+* L) (σ : Representation ℂ P V) : Prop where
  cont : PlaceContinuous κ σ
  irr : σ.IsIrreducible
  det : determinantFinite σ
  rig : ContinuousRigid κ (σ.linHom σ)

omit [FiniteDimensional ℂ V] in
theorem Geometric.precomp (h : Geometric κ σ) (φ : P ≃ₜ* P) :
    Geometric κ (pull σ φ.toMulEquiv.toMonoidHom) :=
  ⟨h.cont.comp φ.continuous,irreducible_pull_dense h.cont φ.surjective.denseRange h.irr,
    h.det.pull _,by rw [pull_linHom]; exact h.rig.precomp φ⟩

theorem geometric_of_pull [ContinuousInv P] (c : PlaceContinuous κ σ) (d : DenseRange s)
    (hr : 0 < r) (pow : ∀ g ∈ S, s (g^r) = 1) (h : Admissible S r (pull σ s)) :
    Geometric κ σ :=
  ⟨c,irreducible_of_pull s h.irr,det_of_pull_dense c d h.det,
    continuousRigid_of_parabolic d hr pow c.linHom (by rw [← pull_linHom]; exact h.rig)⟩

variable [Group.FG G] {p : ℕ} [Fact p.Prime] {ι : ℂ ≃+* PadicAlgCl p}

theorem Geometric.admissible {τ : Representation ℂ (geometric S r) V}
    (h : Geometric ι.toRingHom τ) (hr : 0 < r) :
    Admissible S r (pull τ (project S r)) := by
  refine ⟨irreducible_pull_dense h.cont (project_dense S r) h.irr,h.det.pull _,?_,
    (parabolic_iff_continuous hr h.cont.linHom).mpr h.rig⟩
  intro g hg
  change τ (project S r (g^r)) = 1
  rw [project_power S r hg,map_one]

theorem GoodPrime.geometric (good : GoodPrime V S r p) (hr : 0 < r)
    (ι : ℂ ≃+* PadicAlgCl p) {ρ : Representation ℂ G V} (h : Admissible S r ρ) :
    ∃ τ : Representation ℂ (Companion.geometric S r) V,
      Geometric ι.toRingHom τ ∧ pull τ (project S r) = ρ := by
  obtain ⟨τ,c,e⟩ := good.geometric_extension ι h
  exact ⟨τ,geometric_of_pull c (project_dense S r) hr (fun _ hg => project_power S r hg)
    (e.symm ▸ h),e⟩

end CatLib.Frobenius.External.Companion
