/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 07:56:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.LocalRigidity

/-! # Frobenius action on parabolic classes and tame descent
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

theorem CoefficientAction.stable_local (E : CoefficientAction ρ α)
    (c : PlaceContinuous κ α) {a : A} (st : ∀ x ∈ D, Covered D (E.act a⁻¹ x)) :
    ∀ ⦃w⦄, w ∈ localClasses κ α D →
    E.h1 (κ := κ) c a w ∈ localClasses κ α D := by
  intro w hw
  obtain ⟨z,rfl⟩ := adicCocycles.onto w
  rw [E.h1_class,mk_local]
  intro g hg
  obtain ⟨v,hv⟩ := (st _ hg).exactAt c (mk_local.mp hw)
  exact ⟨ρ a v,by rw [E.z1_apply,hv,map_sub,E.commute]⟩

theorem CoefficientAction.local_rigid (E : CoefficientAction ρ α)
    (c : PlaceContinuous κ α) {a : A} (st : ∀ x ∈ D, Covered D (E.act a⁻¹ x))
    [FiniteDimensional ℂ (localClasses κ α D)]
    (van : ∀ {l : ℂ} {z : adicCocycles κ α}, (∀ g ∈ D, ExactAt z g) →
      ¬End.HasEigenvector (E.h1 (κ := κ) c a) l (mkClass κ α z)) :
    LocalRigid κ α D := by
  by_contra bad
  have : Nontrivial (localClasses κ α D) := Submodule.nontrivial_iff_ne_bot.mpr bad
  obtain ⟨l,h⟩ := End.exists_eigenvalue ((E.h1 (κ := κ) c a).restrict (E.stable_local c st))
  obtain ⟨w,hw⟩ := h.exists_hasEigenvector
  have e : End.HasEigenvector (E.h1 (κ := κ) c a) l w.val :=
    ⟨End.mem_eigenspace_iff.mpr (congrArg Subtype.val hw.apply_eq_smul),fun z => hw.2 (Subtype.ext z)⟩
  have m := w.property
  obtain ⟨z,eq⟩ := adicCocycles.onto w.val
  rw [← eq] at m e
  exact van (mk_local.mp m) e

variable {Q U : Type} [Group Q] [Group U] [TopologicalSpace Q] [TopologicalSpace U]
  [T2Space A] [IsTopologicalGroup A] [CompactSpace B] [T2Space B]
  [IsTopologicalGroup B] [TotallyDisconnectedSpace B]
  [T2Space U] [IsTopologicalGroup U] [CompactSpace Q] [T2Space Q]
  {k : Q →* U} {s : B →* Q} {t : A →* U} {τ : Representation ℂ U V}
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : ℂ ≃+* PadicAlgCl ℓ}

/-- The specialization kernel is allowed to contain wild inertia. -/
theorem FrobeniusMap.below_lifts (F : FrobeniusMap j k s t) (h : OnCovers p s)
    (pr : p.Prime) (cop : ℓ.Coprime p) (c : PlaceContinuous ι.toRingHom τ) (a : A) {R : ℝ}
    (e : F.target.Below c (t a) R) : F.source.Below (F.cont c) a R := by
  apply F.below_of_image c a e
  intro l x _ _
  obtain ⟨z,rfl⟩ := adicCocycles.onto x
  exact F.mem_range_of_residues (h.tame pr F.geom) cop z (by simp)

end CatLib.Frobenius.External.Companion
