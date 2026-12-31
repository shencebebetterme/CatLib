/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 13:46:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ComplexFractions

/-! # The common function field and its faithful deck action -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Diagonal

open MvPolynomial Submodule

variable {n : ℕ} {k K R S : Type} [Field k] [Field K] [Algebra k K]
    [CommRing R] [CommRing S] {x : Fin n → K}

open CatLib.PlaneConfiguration PathGeometry Travel Topology
open ColoredBraid Sphere
variable {m : ℕ} {B G : Type} [CommRing B] [Group G]
    {e : B →+* R} {v : Fin n → R} {ρ : G →* RingAut R} {O S' : Subring R} [Algebra B ℂ]
    {H : Subgroup (Equiv.Perm (Fin n))} {J : Subgroup (RingAut S')}
    {P : Realized m e v ρ O S'} (A : Labels P H J)
variable {ι : Type*} {D : Type} [Group D] {w : Fin n → ι} [IsDomain R]
    {p : ℕ} {lab : Labels P (colorPerm w) J} {pos : 0 < m}
    {f : stabilizer w →* D}

namespace Refinement

variable (M : Refinement p lab pos f)

open Mixed

structure FieldData (M : Refinement p lab pos f) (N : Type) [Field N] [Algebra ℂ N] where
  positive : 0 < n
  model : PointModel M.base
  j : functions M.base →+* N
  z : Fin n → N
  coord : CoordinateField j z
  φ : M.U →* RingAut N
  faithful : Injective φ
  equiv : ∀ g a, φ g (j a) = j (M.stable.action g a)

theorem field_exists (hn : 0 < n) (L : PointModel M.base) :
    ∃ (N : Type) (_ : Field N) (_ : Algebra ℂ N), Nonempty (FieldData M N) := by
  have := L.domain M.ordered_cover hn
  let A := functions M.base
  let N := FractionRing A
  let j := algebraMap A N
  let _ := functionConstants M.base
  let _ := (j.comp (algebraMap ℂ A)).toAlgebra
  let h := coordinates M.base hn M.ordered_cover.surjective
  let z (i) := j ⟨_,sub_functions M.base (h.le (poly_coord _ _ i))⟩
  have H : CoordinateField j z := ⟨IsFractionRing.injective A N,fractions,
    fun c a m => congrArg j (Subtype.ext m),fun i a m => congrArg j (Subtype.ext m)⟩
  let α := IsFractionRing.ringEquivOfRingEquivHom A N
  exact ⟨N,inferInstance,inferInstance,⟨⟨hn,L,j,z,H,α.comp M.stable.action,
    (IsFractionRing.ringEquivOfRingEquivHom_injective A N).comp (M.faithful L),
    fun g a => IsFractionRing.ringEquivOfRingEquiv_algebraMap (M.stable.action g) a⟩⟩⟩

variable {M} {N : Type} [Field N] [Algebra ℂ N]

namespace FieldData
variable (F : FieldData M N)

def orderedAction : M.ordered →* RingAut N := F.φ.comp M.ordered.subtype

theorem galois : Over F.orderedAction (IntermediateField.adjoin ℂ (range F.z)) :=
  F.coord.deck F.positive M.ordered_cover.surjective M.ordered_cover F.model
    (F.faithful.comp Subtype.val_injective) (fun g a => F.equiv g.val a)

theorem independent : AlgebraicIndependent ℂ F.z :=
  F.coord.independent F.positive M.ordered_cover.surjective

def fromLayer : S' →+* N := F.j.comp (M.layerMap F.positive)

theorem layer_var (i) : F.fromLayer (P.var i) = F.z i := F.coord.vars i _ rfl

theorem layer_constant (c : B) : let _ := scalarTower P.params P.layer.le
    F.fromLayer (algebraMap B _ c) = algebraMap ℂ _ (algebraMap B ℂ c) :=
  F.coord.constant _ _ (M.push_constant c)

theorem layer_action (g : M.U) (s : S') :
    F.φ g (F.fromLayer s) = F.fromLayer ((M.a g).val s) := by
  rw [fromLayer,RingHom.comp_apply,F.equiv,M.restrict_layer]; rfl

theorem constants (g : M.U) (a : ℂ) :
    F.φ g (algebraMap ℂ N a) = algebraMap ℂ N a := by
  let c : functions M.base := ⟨_,sub_functions M.base (constant_base M.base a)⟩
  rw [← F.coord.constant a c rfl,F.equiv]
  exact congrArg F.j (Subtype.ext (ContinuousMap.ext fun _ => rfl))

theorem acts (g : M.U) : ∃ τ : colorPerm w, ∀ i, F.φ g (F.z i) = F.z (τ.val i) := by
  obtain ⟨s,h⟩ := lab.acts (M.a g)
  exact ⟨s,fun i => by rw [← F.layer_var,F.layer_action,h,F.layer_var]⟩

theorem all (τ : colorPerm w) : ∃ g : M.U, ∀ i, F.φ g (F.z i) = F.z (τ.val i) := by
  let _ := scalarTower P.params P.layer.le
  let _ := lab.scalar.action
  obtain ⟨u,h⟩ := lab.all τ
  obtain ⟨g,rfl⟩ := M.joint.onto u
  exact ⟨g,fun i => by rw [← F.layer_var,F.layer_action,h,F.layer_var]⟩

include F in
theorem ordered_layer (g : M.ordered) : (M.a g.val).val ∈ P.layer.group := by
  apply lab.fixed
  obtain ⟨τ,h⟩ := lab.acts (M.a g.val)
  intro i
  have t : F.z (τ.val i) = F.z i := by
    have a := (F.galois.fixed _).mpr (IntermediateField.subset_adjoin ℂ (range F.z) (mem_range_self i)) g
    change F.φ g.val (F.z i) = _ at a
    rwa [← F.layer_var,F.layer_action,h,F.layer_var,F.layer_var] at a
  rw [h,F.independent.injective t]

end FieldData

end Refinement

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
