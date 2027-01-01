/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:04:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.DetectedRigidity

/-! # Parabolic cohomology on the tame specialization quotient

Separate primitives at the marked elements suffice. There is no
finite-order assumption on their images.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module LinearMap adicCocycles
variable {A B V K : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
  [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K} {p : ℕ}
  {j : B →* A} {ρ : Representation ℂ A V} {α : Representation ℂ B V}
  {D : Set B} {x y : B}

open groupCohomology

theorem LocalRigid.of_covered {S : Set B} (h : LocalRigid κ α S) (c : PlaceContinuous κ α)
    (cov : ∀ x ∈ S, Covered D x) : LocalRigid κ α D :=
  localRigid_iff.mpr fun z l => localRigid_iff.mp h z fun _ m => (cov _ m).exactAt c l

theorem LocalRigid.of_dense {G : Type} [Group G] {S : Set G} {s : G →* B}
    (d : DenseRange s) (c : PlaceContinuous κ α) (h : Parabolic S (Rep.of (pull α s))) :
    LocalRigid κ α (s '' S) := by
  apply localRigid_iff.mpr
  intro z loc
  let b : cocycles₁ (Rep.of (pull α s)) := Boundary.restrict z.val s
  obtain ⟨w,hw⟩ := (H1π_eq_zero_iff b).mp (h b (fun g hg => loc _ ⟨g,hg,rfl⟩))
  exact (class_zero z).mpr ⟨w,((c.map (LinearMap.applyₗ w)).sub (.const w)).dense_ext
    (adicCocycles.continuous z) d (fun g => congrFun hw g)⟩

variable [T2Space B] {ℓ : ℕ} [Fact ℓ.Prime] {ι : ℂ ≃+* PadicAlgCl ℓ}

theorem OnCovers.local_pull [IsTopologicalGroup A] [TotallyDisconnectedSpace A]
    [CompactSpace A] [T2Space A] {s : A →* B} (h : OnCovers p s) (u : Comparison p s)
    (cop : ℓ.Coprime p) (c : PlaceContinuous ι.toRingHom α) {S : Set A}
    (rigid : LocalRigid ι.toRingHom α (s '' S)) :
    LocalRigid ι.toRingHom (pull α s) S := by
  apply localRigid_iff.mpr
  intro z loc
  obtain ⟨b,hb,e⟩ := h.cocycle u cop c z.val z.property
  let w : adicCocycles ι.toRingHom α := ⟨b,hb⟩
  have t : ∀ g ∈ s '' S, ExactAt w g := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨v,hv⟩ := loc x hx
    exact ⟨v,(e x).trans hv⟩
  obtain ⟨v,hv⟩ := (class_zero w).mp (localRigid_iff.mp rigid _ t)
  exact (class_zero z).mpr ⟨v,fun x => (hv _).trans (e x)⟩

theorem OnCovers.parabolic_iff {G : Type} [Group G] [Group.FG G] [FiniteDimensional ℂ V]
    {s : completion G →* B} (h : OnCovers p s) (u : Comparison p s)
    (cop : ℓ.Coprime p) (c : PlaceContinuous ι.toRingHom α) (S : Set G) :
    Parabolic S (Rep.of (pull α (s.comp (incl G)))) ↔
      LocalRigid ι.toRingHom α (s.comp (incl G) '' S) := by
  refine ⟨LocalRigid.of_dense (u.onto.denseRange.comp (incl_dense G) u.cont) c,?_⟩
  intro rigid b loc
  obtain ⟨z,cz,ez⟩ := extend_cocycle (τ := pull α s) (c.comp u.cont) b
  have H := h.local_pull u cop c (S := incl G '' S) (by rw [Set.image_image]; exact rigid)
  let w : adicCocycles ι.toRingHom (pull α s) := ⟨z,cz⟩
  have t : ∀ g ∈ incl G '' S, ExactAt w g := by
    rintro _ ⟨x,m,rfl⟩
    obtain ⟨v,hv⟩ := loc x m
    exact ⟨v,(ez x).trans hv⟩
  obtain ⟨v,hv⟩ := (class_zero w).mp (localRigid_iff.mp H _ t)
  exact (H1π_eq_zero_iff b).mpr ⟨v,funext fun x => (hv _).trans (ez x)⟩

end CatLib.Frobenius.External.Companion
