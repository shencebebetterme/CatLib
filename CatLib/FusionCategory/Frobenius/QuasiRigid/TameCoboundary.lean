/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 07:38:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.TameGenerator
public import CatLib.FusionCategory.Frobenius.QuasiRigid.MarkedResidues
public import CatLib.FusionCategory.Frobenius.WildResidues

/-! # Test local coboundaries on a single tame generator

When exactness fails the invariant pairing yields an inertia-fixed
vector detecting the local class.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 540000

open Module LinearMap adicCocycles
variable {A B V : Type} [Group A] [TopologicalSpace A] [T2Space A] [IsTopologicalGroup A]
  [Group B] [TopologicalSpace B] [CompactSpace B]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {j : B →* A} {ρ : Representation ℂ A V} {I : Subgroup A} {q p ℓ : ℕ} [Fact ℓ.Prime]
  {κ : ℂ ≃+* PadicAlgCl ℓ} {a : A} {t : B} {l : ℂ}

namespace NormalInclusion
variable (N : NormalInclusion j) (P : InvariantForm ρ)
variable (z : adicCocycles κ.toRingHom (pull ρ j))

include N in
omit [IsTopologicalGroup A] [FiniteDimensional ℂ V] in
theorem extend_local (hp : ℓ.Coprime p) (c : PlaceContinuous κ.toRingHom ρ)
    (geom : I ≤ j.range) (kill : ∀ y ∈ I, Primary p y → ρ y = 1)
    (gen : TameGenerator p I (j t)) (h : ExactAt (α := pull ρ j) z t) :
    ∃ v : V, ∀ g : B, j g ∈ I → eval g z = ρ (j g) v - v := by
  obtain ⟨v,hv⟩ := h
  change eval t z = ρ (j t) v - v at hv
  let w := z - delta (α := pull ρ j) (c.comp N.continuous) v
  have e (g) : eval g w = eval g z - (ρ (j g) v - v) := rfl
  have cl : IsClosed (zeros w : Set B) := (adicCocycles.continuous w).closed_equal (.const 0)
  have le : I ≤ (zeros w).map j := by
    apply gen.2 _ (N.continuous.isClosedMap _ cl)
    · intro y m a
      obtain ⟨b,rfl⟩ := geom m
      have h : Primary p b :=
        (N.continuous.isClosedEmbedding N.injective).isInducing.tendsto_nhds_iff.mpr
          (by simpa only [Primary,Function.comp_def,map_one,map_pow] using a)
      exact ⟨b,primary_cocycle_zero (σ := pull ρ j) hp w.val w.property b h (kill _ m a),rfl⟩
    exact ⟨t,show eval t w = 0 by rw [e,hv,sub_self],rfl⟩
  refine ⟨v,fun g m => ?_⟩
  obtain ⟨b,hb,q⟩ := le m
  obtain rfl := N.injective q
  exact sub_eq_zero.mp ((e _).symm.trans hb)

omit [T2Space A] [IsTopologicalGroup A] [CompactSpace B] [FiniteDimensional ℂ V] in
theorem local_dual (c : PlaceContinuous κ.toRingHom ρ)
    (kill : ∀ y ∈ I, Primary p y → ρ y = 1) (gen : TameGenerator p I (j t))
    (ne : ¬ExactAt (α := pull ρ j) z t) :
    ∃ u : V, (∀ g ∈ I, ρ g u = u) ∧ P.form u (eval t z) ≠ 0 := by
  have h : eval t z ∉ LinearMap.range (ρ (j t) - (1 : End ℂ V)) := by
    rintro ⟨v,e⟩
    apply ne
    refine ⟨v,?_⟩
    change ρ (j t) v - v = eval t z at e
    exact e.symm
  obtain ⟨f,n,k⟩ := Submodule.exists_le_ker_of_notMem h
  obtain ⟨u,rfl⟩ := P.form.surjective f
  have e : ρ (j t) u = u := by
    apply P.form.injective
    apply LinearMap.ext
    intro x
    let v := ρ (j t)⁻¹ x
    have a : ρ (j t) v = x := ρ.self_inv_apply _ _
    have w : P.form u (ρ (j t) v - v) = 0 := k ⟨v,rfl⟩
    rw [map_sub] at w
    exact (congrArg (P.form (ρ (j t) u)) a.symm).trans
      ((P.invariant _ u v).trans ((sub_eq_zero.mp w).symm.trans (congrArg (P.form u) a)))
  let L : Subgroup A := {
    carrier := {g | ρ g u = u}
    one_mem' := by simp
    mul_mem' := by
      intro a b ha hb
      change ρ (a*b) u = u
      rw [map_mul,End.mul_apply,show ρ b u = u from hb]
      exact ha
    inv_mem' := by
      intro a ha
      exact (congrArg (ρ a⁻¹) (show ρ a u = u from ha).symm).trans (ρ.inv_self_apply _ _) }
  have cl : IsClosed (L : Set A) := (c.map (LinearMap.applyₗ u)).closed_equal (.const u)
  have sub := gen.2 L cl (fun y m h => show ρ y u = u by rw [kill _ m h,End.one_apply]) e
  exact ⟨u,fun _ m => sub m,n⟩

end NormalInclusion

end CatLib.Frobenius.External.Companion
