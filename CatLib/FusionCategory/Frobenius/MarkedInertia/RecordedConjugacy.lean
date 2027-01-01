/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:46:22 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.PrimitiveMonodromy

/-! # Conjugacy of a recorded loop with its deck transformation
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Travel MulOpposite PathGeometry
open scoped unitInterval
variable {n m : ℕ} {B R G : Type} [CommRing B] [CommRing R] [Group G]
    {e : B →+* R} {v : Fin n → R} {ρ : G →* RingAut R} {D S : Subring R} [Algebra B ℂ]
    {H : Subgroup (Equiv.Perm (Fin n))} {Q : Subgroup (RingAut S)}
    {P : Realized m e v ρ D S}

variable {X N : Type} [TopologicalSpace X] [Group N] {q : Space n → X}
    [IsDomain R] (A : Labels P H Q) (M : Marking H q)


section
variable {Z Y J : Type} [TopologicalSpace Z] [TopologicalSpace Y] [Group J]
    {u : Y → Z} [MulAction J Y] {x : Z}

theorem record_conjugate (C : IsQuotientCoveringMap u J) (π : J →* N)
    {g : J} {p : Path x x} (h : Moves C p g) :
    IsConj (π g) (walk (record C π) p) := by
  suffices ∀ v : u ⁻¹' {x}, IsConj (π g)
      (π (Transport.loops C v (op (FundamentalGroup.fromPath (.mk p))))) from this (pick C x)
  intro v
  obtain ⟨w,b⟩ := h
  obtain ⟨a,rfl⟩ := C.exists_toPermFiber_eq w v
  have t : C.fundamentalGroupToMulOpposite w (FundamentalGroup.fromPath (.mk p)) = op g :=
    C.fundamentalGroupToMulOpposite_apply_eq_iff.mpr (congrArg Subtype.val b.symm)
  simp only [Transport.loops,MonoidHom.coe_mk,OneHom.coe_mk,unop_op,
    C.fundamentalGroupToMulOpposite_toPermFiber,t,map_mul,map_inv]
  exact isConj_iff.mpr ⟨_,rfl⟩

end

include M in
theorem Labels.records_conjugacy (pos : 0 < m) (π : Q →* N) (sur : Surjective π) :
    let _ := scalarTower P.params P.layer.le
    let _ := A.scalar.action
    let T := record (A.regular M pos) π
    (∀ x, Surjective (read T x)) ∧
      ∀ {x : Space n} (p : Path x x), ∃ g : P.layer.group,
        (∀ {y : Space n} {d : Path y y} {r : Path x y}, Fills r d p r → Endpoint P d g.val) ∧
        IsConj (π ⟨g.val,A.contains g.property⟩) (walk T (p.map M.loc.continuous)) := by
  let _ := scalarTower P.params P.layer.le
  have := P.paths
  let _ := A.scalar.action
  let _ := P.scalar.action
  let C := A.regular M pos
  let D := P.regular pos
  refine ⟨record_surj C π sur,fun {x} p => ?_⟩
  let g := Transport.loops D (pick D x) (op (FundamentalGroup.fromPath (.mk p)))
  have h : Moves D p g := loop_moves D p _
  refine ⟨g,fun {y d r} a => ?_,?_⟩
  · obtain ⟨l,b,z⟩ := (h.along a).lift
    refine ⟨l,b,fun u => ?_⟩
    rw [z]
    change (l 0).hom (g.val.symm (g.val u)) = _
    rw [RingEquiv.symm_apply_apply]
  · obtain ⟨l,b,z⟩ := h.lift
    apply record_conjugate C π
    refine from_lift C l ?_ z
    exact congrArg (q ∘ ·) b


end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
