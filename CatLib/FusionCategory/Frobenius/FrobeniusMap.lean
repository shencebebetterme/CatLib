/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:08:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ParabolicWeights
public import CatLib.FusionCategory.Frobenius.CocycleDescent

/-! # Detecting first cohomology by a surjective geometric map

The geometric and arithmetic maps commute with the inclusions.
The geometric map is onto. Restriction detects eigenclasses and
carries them into the classes killed on the specified powers.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {A B Q U V K : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
  [Group Q] [TopologicalSpace Q] [Group U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K}
  {j : B →* A} {k : Q →* U} {s : B →* Q} {t : A →* U} {ρ : Representation ℂ U V}
  {D : Set B} {q r : ℕ}

/-- A commutative square with geometrically surjective map. -/
structure FrobeniusMap (j : B →* A) (k : Q →* U) (s : B →* Q) (t : A →* U) : Prop where
  source : NormalInclusion j
  target : NormalInclusion k
  geom : Continuous s
  arith : Continuous t
  surj : Function.Surjective s
  commute : ∀ b, t (j b) = k (s b)

namespace FrobeniusMap

variable (F : FrobeniusMap j k s t)

include F in
theorem action (a : A) (b : B) : s (F.source.action a b) = F.target.action (t a) (s b) := by
  apply F.target.injective
  rw [← F.commute,F.source.conjugate,map_mul,map_mul,map_inv,F.commute,F.target.conjugate]

include F in
theorem agrees (ρ : Representation ℂ U V) :
    pull (pull ρ t) j = pull (pull ρ k) s := by
  apply MonoidHom.ext
  intro b
  exact congrArg ρ (F.commute b)

def restriction (ρ : Representation ℂ U V) :
    CoefficientMap s (pull ρ k) (pull (pull ρ t) j) where
  cont := F.geom
  linear := LinearMap.id
  equivariant b v := congrArg (fun u => ρ u v) (F.commute b).symm

theorem injective (ρ : Representation ℂ U V) (κ : ℂ →+* K) :
    Function.Injective ((F.restriction ρ).first κ) :=
  (F.restriction ρ).surjection F.surj Function.injective_id (fun v _ => ⟨v,rfl⟩)

include F in
theorem cont (c : PlaceContinuous κ ρ) : PlaceContinuous κ (pull ρ t) := c.comp F.arith

include F in
theorem trivial (kill : ∀ x ∈ D, s (x^r) = 1) (ρ : Representation ℂ U V) :
    ∀ x ∈ D, pull (pull ρ t) j (x^r) = 1 := by
  intro x m
  change ρ (t (j (x ^ r))) = 1
  rw [F.commute,kill _ m,map_one,map_one]

theorem parabolic (kill : ∀ x ∈ D, s (x^r) = 1)
    (v : adicH1 κ (pull ρ k)) : (F.restriction ρ).first κ v ∈
      parabolicClasses κ (pull (pull ρ t) j) D r := by
  obtain ⟨z,rfl⟩ := adicCocycles.onto v
  rw [CoefficientMap.first_class]
  exact ⟨_,fun x m => by rw [CoefficientMap.eval_cocycle,kill x m,eval_one,map_zero],rfl⟩

variable [T2Space A] [IsTopologicalGroup A] [CompactSpace B]
  [T2Space U] [IsTopologicalGroup U] [CompactSpace Q]

theorem transfer (c : PlaceContinuous κ ρ) (a : A) {l : ℂ} {x : adicH1 κ (pull ρ k)}
    (h : End.HasEigenvector ((F.target.coefficients ρ).h1 (κ := κ)
      (c.comp F.target.continuous) (t a)) l x) :
    End.HasEigenvector ((F.source.coefficients (pull ρ t)).h1 (κ := κ)
      ((F.cont c).comp F.source.continuous) a) l ((F.restriction ρ).first κ x) := by
  refine ⟨End.mem_eigenspace_iff.mpr ?_,fun e => h.2 (F.injective ρ κ (e.trans (map_zero _).symm))⟩
  have e := End.mem_eigenspace_iff.mp h.1
  have h' := (F.restriction ρ).natural (κ := κ)
    ((F.cont c).comp F.source.continuous) (c.comp F.target.continuous)
    (F.source.coefficients (pull ρ t)) (F.target.coefficients ρ) a (t a) (fun _ => rfl)
    (fun b => by rw [NormalInclusion.coefficients_act,F.action,map_inv]; rfl) x
  rw [e,map_smul] at h'
  exact h'

end FrobeniusMap

end CatLib.Frobenius.External.Companion
