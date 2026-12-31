/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 23:47:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TransportableSystems

/-! # A finite orbit as one representation with Frobenius transport -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association

open Sphere Hodge Hodge.Weighted groupCohomology
variable {n r ℓ p k : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {U : End ℂ V} {f : FreePair}
    {D : Pencil.Chart first (GroupOf r n)} {σ : GroupOf r n →ₜ* GroupOf r n}
    {ρ : Representation ℂ (GroupOf r n) V} {τ : Representation ℂ (Ordered r n) V}

namespace Orbit
variable {G : Type} [Group G] [TopologicalSpace G]
    {α : G →ₜ* G} {π : Representation ℂ G V}

def system (α : G →ₜ* G) (π : Representation ℂ G V) (k : ℕ)
    (i : Fin (k+1)) : Representation ℂ G V :=
  π.comp (Pencil.power α.toMonoidHom i.val)

def shift (U : End ℂ V) (k : ℕ) : End ℂ (Fin (k+1) → V) :=
  LinearMap.pi fun i => if h : i.val < k then LinearMap.proj ⟨i.val+1,by omega⟩
    else U.comp (LinearMap.proj 0)

theorem shift_apply (U : End ℂ V) (k : ℕ) (v : Fin (k+1) → V) (i : Fin (k+1)) :
    shift U k v i = if h : i.val < k then v ⟨i.val+1,by omega⟩ else U (v 0) := by
  unfold shift
  rw [LinearMap.pi_apply]
  split <;> rfl

/-- The last component uses the comparison for the return map. -/
theorem moves (h : ∀ g, U * π g = π (α^[k+1] g) * U) (g : G) :
    shift U k * bundle (system α π k) g = bundle (system α π k) (α g) * shift U k := by
  apply LinearMap.ext
  intro v
  funext i
  rw [End.mul_apply,End.mul_apply,shift_apply]
  change _ = π (Pencil.power α.toMonoidHom i.val (α g)) (shift U k v i)
  rw [shift_apply,Pencil.power_iterate]
  split
  · rename_i e
    change π (Pencil.power α.toMonoidHom (i.val+1) g) _ = _
    rw [Pencil.power_iterate,iterate_succ_apply]
    rfl
  have t : i.val = k := by omega
  rw [t]
  have m := LinearMap.congr_fun (h g) (v 0)
  rw [End.mul_apply,End.mul_apply,iterate_succ_apply] at m
  exact m

theorem shift_unit [FiniteDimensional ℂ V] (u : IsUnit U) (k : ℕ) : IsUnit (shift U k) := by
  have e : Injective (shift U k) := by
    intro v w h
    funext i
    obtain ⟨_|i,l⟩ := i
    · have m := congrFun h (Fin.last k)
      rw [shift_apply,shift_apply,dite_eq_right (by simp),dite_eq_right (by simp)] at m
      exact ((End.isUnit_iff _).mp u).1 m
    have m := congrFun h ⟨i,by omega⟩
    rw [shift_apply,shift_apply,dite_eq_left (by simp; omega),dite_eq_left (by simp; omega)] at m
    exact m
  exact (End.isUnit_iff _).mpr ⟨e,LinearMap.surjective_of_injective e⟩

theorem semi (a : Surjective α) (s : π.IsSemisimpleRepresentation) (k : ℕ) (i : Fin (k+1)) :
    (system α π k i).IsSemisimpleRepresentation := by
  have e : Surjective (Pencil.power α.toMonoidHom i.val) := by
    intro g
    obtain ⟨x,h⟩ := a.iterate i.val g
    exact ⟨x,by rw [Pencil.power_iterate]; exact h⟩
  apply (RepresentationTheory.semisimple_iff_of_span_eq π _ ?_).mp s
  congr 1
  apply Set.Subset.antisymm _ (Set.range_comp_subset_range _ _)
  rintro _ ⟨g,rfl⟩
  obtain ⟨x,rfl⟩ := e g
  exact ⟨x,rfl⟩

theorem cont (c : PlaceContinuous κ.toRingHom π) (α : G →ₜ* G) (k : ℕ) (i : Fin (k+1)) :
    PlaceContinuous κ.toRingHom (system α π k i) := by
  refine c.comp (p := Pencil.power α.toMonoidHom i.val) ?_
  have h : (Pencil.power α.toMonoidHom i.val : G → G) = α^[i.val] :=
    funext (Pencil.power_iterate _ _)
  rw [h]
  exact α.continuous.iterate _

variable {ι : Type} [Fintype ι] {R : ι → Representation ℂ G V}

theorem bundle_cont [FiniteDimensional ℂ V] (c : ∀ i, PlaceContinuous κ.toRingHom (R i)) :
    PlaceContinuous κ.toRingHom (bundle R) := by
  apply PlaceContinuous.operator
  intro v
  apply PlaceContinuous.of_tests (fun t : ι × Dual ℂ V => t.2.comp (LinearMap.proj t.1))
  · intro z e
    funext i
    change z i = 0
    by_contra l
    obtain ⟨g,h⟩ := Projective.exists_dual_eq_one ℂ l
    exact zero_ne_one ((e (i,g)).symm.trans h)
  rintro ⟨i,b⟩
  exact (c i).map (LinearMap.applyₗ (v i)) b

omit [TopologicalSpace G] [Fintype ι] in
theorem bundle_avoids (h : ∀ i, Avoids κ p (R i)) : Avoids κ p (bundle R) := by
  let pick (i : ι) : End ℂ (ι → V) →ₗ[ℂ] End ℂ V :=
    { toFun := fun x => (LinearMap.proj i).comp
        (x.comp (LinearMap.single (R := ℂ) (φ := fun _ : ι => V) i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have a (i) (g : G) : pick i (bundle R g) = R i g := by
    apply LinearMap.ext
    intro v
    change R i g (LinearMap.single (R := ℂ) (φ := fun _ : ι => V) i v i) = _
    simp
  intro g m
  apply LinearMap.ext
  intro v
  funext i
  have e : R i g = 1 := by
    apply h i
    intro l
    have y := m (l.comp (pick i))
    have u : pick i 1 = 1 := by simpa only [map_one] using a i 1
    simp only [LinearMap.comp_apply,a,u] at y
    exact y
  change R i g (v i) = v i
  rw [e,End.one_apply]

end Orbit

end Association

end CatLib.Frobenius.Growth
