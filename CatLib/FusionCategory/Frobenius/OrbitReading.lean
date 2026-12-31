/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:49:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CoverTransport
public import CatLib.FusionCategory.Frobenius.ColoredCover

/-! # Reading a loop on the ordered and colored spaces -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Diagonal

open Travel MulOpposite PathGeometry
open scoped unitInterval
variable {n m : ℕ} {B R G : Type} [CommRing B] [CommRing R] [Group G]
    {e : B →+* R} {v : Fin n → R} {ρ : G →* RingAut R} {D S : Subring R} [Algebra B ℂ]
    {H : Subgroup (Equiv.Perm (Fin n))} {Q : Subgroup (RingAut S)}
    {P : Realized m e v ρ D S}

def Endpoint (P : Realized m e v ρ D S) {x : Space n} (p : Path x x) (g : RingAut S) : Prop :=
  let _ := scalarTower P.params P.layer.le
  ∃ l : C(I,Point B S), P.project ∘ l = p ∧ ∀ a, (l 1).hom (g a) = (l 0).hom a

variable {X N : Type} [TopologicalSpace X] [Group N] {q : Space n → X}
    [IsDomain R] (A : Labels P H Q) (M : Marking H q)

omit [IsDomain R] in
theorem Realized.scalar (P : Realized m e v ρ D S) :
    let _ := scalarTower P.params P.layer.le
    Point.Preserves B P.layer.group := by
  let _ := P.params.scalars
  let _ := scalarTower P.params P.layer.le
  exact P.layer.preserves (B := B) (fun _ => rfl)

theorem Realized.regular (P : Realized m e v ρ D S) (pos : 0 < m) :
    let _ := scalarTower P.params P.layer.le
    let _ := P.scalar.action
    IsQuotientCoveringMap P.project P.layer.group := by
  let _ := scalarTower P.params P.layer.le
  exact P.scalar.regular P.local_projection P.onto P.orbit (P.layer.free_point pos)

include M in
theorem Labels.recorded (pos : 0 < m) (π : Q →* N) (sur : Surjective π) :
    let _ := scalarTower P.params P.layer.le
    let _ := A.scalar.action
    let T := record (A.regular M pos) π
    (∀ x, Surjective (read T x)) ∧
      ∀ {x : Space n} (p : Path x x), ∃ g : P.layer.group,
        (∀ {y : Space n} {d : Path y y} {r : Path x y}, Fills r d p r → Endpoint P d g.val) ∧
        ∀ j : ℕ, π ⟨g.val,A.contains g.property⟩ ^ j = 1 → walk T (p.map M.loc.continuous) ^ j = 1 := by
  let _ := scalarTower P.params P.layer.le
  have := P.paths
  let _ := A.scalar.action
  let _ := P.scalar.action
  let C := A.regular M pos
  let D := P.regular pos
  refine ⟨record_surj C π sur,fun {x} p => ?_⟩
  let g := Transport.loops D (pick D x) (op (FundamentalGroup.fromPath (.mk p)))
  have h : Moves D p g := loop_moves D p _
  refine ⟨g,fun {y d r} a => ?_,fun j e => ?_⟩
  · obtain ⟨l,b,z⟩ := (h.along a).lift
    refine ⟨l,b,fun u => ?_⟩
    rw [z]
    change (l 0).hom (g.val.symm (g.val u)) = _
    rw [RingEquiv.symm_apply_apply]
  · obtain ⟨l,b,z⟩ := h.lift
    apply record_power C π _ e
    refine from_lift C l ?_ z
    exact congrArg (q ∘ ·) b

include M in
theorem Labels.reading (pos : 0 < m) (π : Q →* N) (sur : Surjective π) :
    ∃ T : Reading X N, (∀ x, Surjective (read T x)) ∧
      ∀ {x : Space n} (p : Path x x), ∃ g : P.layer.group,
        (∀ {y : Space n} {d : Path y y} {r : Path x y}, Fills r d p r → Endpoint P d g.val) ∧
        ∀ j : ℕ, π ⟨g.val,A.contains g.property⟩ ^ j = 1 → walk T (p.map M.loc.continuous) ^ j = 1 := by
  let _ := scalarTower P.params P.layer.le
  let _ := A.scalar.action
  exact ⟨_,A.recorded M pos π sur⟩

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
