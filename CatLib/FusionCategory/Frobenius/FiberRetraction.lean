/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 06:52:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiberMaps

/-! # A retraction on first cohomology

An equivariant section of the geometric groups and an arithmetic
projection on coefficients split the inflation map. This applies
even when only the fiber has finite dimensional cohomology.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {M B Q A U V K : Type} [Group M] [Group B] [Group Q] [Group A] [Group U]
  [TopologicalSpace M] [TopologicalSpace B] [TopologicalSpace Q]
  [TopologicalSpace A] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K}
  {i : M →* B} {q : B →* Q} {j : B →* A} {k : Q →* U} {p : A →* U}
  {ρ : Representation ℂ A V}

namespace FiberSequence

variable (S : FiberSequence j k i q p)
variable [CompactSpace M] [T2Space A] [IsTopologicalGroup A]
variable [T2Space B] [IsTopologicalGroup B]

local notation "β" => pull ρ (j.comp i)
local notation "α₀" => pull ρ j
local notation "L" => S.directZero ρ
omit [T2Space B] [IsTopologicalGroup B] in
/-- The projection onto the vertical invariants is equivariant for
the whole arithmetic group. -/
theorem arithmetic_projections (h : InvariantProjections ρ) : InvariantProjections L := by
  intro H hH
  obtain ⟨P,m,f,e⟩ := h (H.comap p) (by infer_instance)
  have hm (v) : P v ∈ (β).invariants := fun x =>
    m v ⟨j (i x),show p (j (i x)) ∈ H by rw [S.commute,S.geom.kill,map_one]; exact H.one_mem⟩
  let T := P.restrict (p := (β).invariants) (fun x _ => hm x)
  refine ⟨T,?_,?_,?_⟩
  · rintro v ⟨x,hx⟩
    obtain ⟨a,rfl⟩ := S.onto x
    apply Subtype.ext
    change (S.directZero ρ (p a) (T v)).val = _
    rw [S.directZero_comp]
    exact m v.val ⟨a,hx⟩
  · intro v hv
    apply Subtype.ext
    apply f
    intro b
    have g : S.directZero ρ (p b.val) v = v := hv ⟨_,b.property⟩
    rw [S.directZero_comp] at g
    exact congrArg Subtype.val g
  intro x v
  obtain ⟨a,rfl⟩ := S.onto x
  rw [S.directZero_comp]
  exact Subtype.ext (e a v.val)

variable (c : PlaceContinuous κ ρ)

/-- The required projection for the geometric fiber follows from
the arithmetic one. -/
theorem onto_arithmetic [FiniteDimensional ℂ V] [FiniteDimensional ℂ (adicCocycles κ β)]
    (proj : InvariantProjections ρ) : Function.Surjective (S.restrictOne c) := by
  rintro ⟨x,hx⟩
  obtain ⟨z,rfl⟩ := adicCocycles.onto x
  have m : mkClass κ β z ∈ (pull (pull (S.directOne c) k) q).invariants := fun b => hx (q b)
  rw [S.pull_one] at m
  obtain ⟨P,h,f,e⟩ := S.fiber.projections proj
  obtain ⟨y,hy⟩ := S.geom.extend_with_projection (S.total_cont c) h f (fun b => e (j b)) z m
  refine ⟨mkClass κ α₀ y,Subtype.ext ?_⟩
  rw [show (S.restrictOne c (mkClass κ α₀ y)).val =
    (S.geom.restriction (S.total_cont c) (mkClass κ α₀ y)).val from rfl,S.geom.restriction_class]
  exact congrArg (mkClass κ β) (adicCocycles.ext hy)

variable [CompactSpace B] [CompactSpace Q] [T2Space U] [IsTopologicalGroup U]

/-- Only the chosen lift of Frobenius needs to respect the section. -/
def Stable (a : A) : Prop := ∀ x,
  S.geom.lift (S.base.action (p a)⁻¹ x) = S.total.action a⁻¹ (S.geom.lift x)

theorem retraction (d : PlaceContinuous κ (pull L k)) (a : A) (stable : S.Stable a)
    (proj : InvariantProjections ρ) :
    ∃ r : adicH1 κ α₀ →ₗ[ℂ] adicH1 κ (pull L k),
      (∀ x, r ((S.inflate ρ).first κ x) = x) ∧
      ∀ y, (S.base.coefficients L).h1 d (p a) (r y) =
        r ((S.total.coefficients ρ).h1 (S.total_cont c) a y) := by
  obtain ⟨P,m,f,e⟩ := S.fiber.projections proj
  have equiv (v : V) (b : A) :
      S.directZero ρ (p b) (⟨P v,m v⟩ : (β).invariants) = ⟨_,m (ρ b v)⟩ := by
    rw [S.directZero_comp]
    exact Subtype.ext (e b v).symm
  let T : CoefficientMap S.geom.lift α₀ (pull L k) := {
    cont := S.geom.lift_continuous
    linear := P.codRestrict (β).invariants m
    equivariant := fun x v => by
      have h := equiv v (j (S.geom.lift x))
      rw [S.commute,S.geom.right] at h
      exact h.symm }
  refine ⟨T.first κ,?_,T.natural d (S.total_cont c) _ _ _ _ (fun v => equiv v a) stable⟩
  intro x
  obtain ⟨z,rfl⟩ := adicCocycles.onto x
  rw [CoefficientMap.first_class,CoefficientMap.first_class]
  apply congrArg (mkClass κ _)
  apply adicCocycles.ext
  intro b
  change T.linear ((eval (q (S.geom.lift b)) z).val) = _
  rw [S.geom.right]
  exact Subtype.ext (f _ (eval b z).property)

end FiberSequence

end CatLib.Frobenius.External.Companion
