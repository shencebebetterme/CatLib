/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:58:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.ClosedFrames

/-! # The framed failure locus for a stable test
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 870000

open Axes Module Growth.Torus
variable {G D R S T : Type} [Group G] [Fintype D] [DecidableEq D]
    [CommRing R] [CommRing S] [CommRing T] {b : D → G} {o : D}
    {A : Representation ℂ G (D → ℂ)}
variable [Group.FG G] {B : MRep G D R}
variable {x : Indices G D → ℂ} {y : Indices G D → R}

open Filter

/-- A test on finite-dimensional complex systems, stable on polynomial families
and inherited by summands of finite powers. -/
structure Criterion (G : Type) [Group G] where
  ok : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
    Representation ℂ G V → Prop
  retract : ∀ {V W D : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [Fintype D]
    {ρ : Representation ℂ G V} {π : Representation ℂ G W},
    Summand ρ (copies π D) → ok π → ok ρ
  varies : ∀ {Ω I D : Type} [Fintype D] {x : Ω → I → ℂ}
    {X : Ω → Representation ℂ G (D → ℂ)}, Action x X →
    ∀ z, ∀ᶠ w in around x z, ok (X w) ↔ ok (X z)

namespace Criterion

variable (C : Criterion G)

omit [Group.FG G] in
theorem project {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ρ : Representation ℂ G V} {π : Representation ℂ G W}
    (u : Summand ρ π) : C.ok π → C.ok ρ :=
  C.retract (u.trans (show Summand π (copies π Unit) from
    ⟨LinearMap.pi (fun _ => LinearMap.id),LinearMap.proj (),fun _ => rfl,
      fun _ _ => rfl,fun _ _ => rfl⟩))

def Bad (b : D → G) (o : D) (x : Indices G D → ℂ) : Prop :=
  ∃ A : MRep G D ℂ, encode A = x ∧ Based b o A ∧
    (linear A).IsSemisimpleRepresentation ∧ ¬ C.ok (linear A)

theorem bad_iff {A : MRep G D ℂ} (u : Based b o A) :
    C.Bad b o (encode A) ↔ (linear A).IsSemisimpleRepresentation ∧ ¬ C.ok (linear A) := by
  constructor
  · rintro ⟨T,t,_,h⟩
    obtain rfl := encode_injective t
    exact h
  exact fun h => ⟨A,rfl,u,h⟩

theorem bad_stable (b : D → G) (o : D) : Stable (C.Bad b o) := by
  intro z
  by_cases u : Equations b o z
  · let F : MRep G D ℂ → MRep G D ℂ := id
    have a := generator_action F
    have h := eventually_comap.mp ((a.semisimple u.lift).and (C.varies a u.lift))
    change ∀ᶠ w in near (encode u.lift), _ at h
    rw [u.encode_lift] at h
    filter_upwards [h,near_specializes z] with w t e
    let v := u.specialize e
    obtain ⟨s,q⟩ := t v.lift v.encode_lift
    have hw := C.bad_iff v.based
    have hz := C.bad_iff u.based
    rw [v.encode_lift] at hw
    rw [u.encode_lift] at hz
    exact hw.trans ((and_congr s (not_congr q)).trans hz.symm)
  filter_upwards [Equations.stable b o z] with w h
  have no (x) (a : C.Bad b o x) : Equations b o x := by
    obtain ⟨A,rfl,t,_⟩ := a
    exact t.equations
  exact iff_of_false (fun a => u (h.mp (no w a))) (fun a => u (no z a))

theorem bad_disc (x) (a : C.Bad b o x) : atPoint x (discriminant b) ≠ 0 := by
  obtain ⟨A,rfl,t,s,_⟩ := a
  rw [eval_discriminant]
  have h := t.linear.gram_unit.mpr s
  rw [matrices_linear] at h
  exact h.ne_zero

end Criterion
end CatLib.Frobenius.Deformation
