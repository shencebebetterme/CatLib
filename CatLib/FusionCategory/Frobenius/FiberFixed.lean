/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 03:33:05 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiberInduction

/-! # The fixed space over the total group

Taking invariants along the fiber and then the base recovers the
invariants with their original arithmetic action.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {M B Q A U V K : Type} [Group M] [Group B] [Group Q] [Group A] [Group U]
  [TopologicalSpace M] [TopologicalSpace B] [TopologicalSpace Q]
  [TopologicalSpace A] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K}
  {i : M →* B} {q : B →* Q} {j : B →* A} {k : Q →* U} {p : A →* U}
  {ρ : Representation ℂ A V}

namespace FiberSequence

variable (S : FiberSequence j k i q p) [CompactSpace M] [T2Space A] [IsTopologicalGroup A]

def invariantEquiv (ρ : Representation ℂ A V) :
    (pull ρ j).invariants ≃ₗ[ℂ] (pull (S.directZero ρ) k).invariants where
  toFun x := ⟨⟨x.val,fun m => x.property (i m)⟩,by
    intro y
    obtain ⟨b,rfl⟩ := S.geom.surjective y
    apply Subtype.ext
    change (S.directZero ρ (k (q b)) _).val = _
    rw [← S.commute,S.directZero_comp]
    exact x.property b⟩
  invFun x := ⟨x.val.val,by
    intro b
    have e : S.directZero ρ (k (q b)) x.val = x.val := x.property (q b)
    rw [← S.commute,S.directZero_comp] at e
    exact congrArg Subtype.val e⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem fixed_roots [CompactSpace Q] [CompactSpace B] [T2Space U] [IsTopologicalGroup U]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ A V) (a : A) :
    S.total.invariantRoots ρ a = S.base.invariantRoots (S.directZero ρ) (p a) := by
  let e := S.invariantEquiv ρ
  have h : e.conj ((S.total.coefficients ρ).h0 a) =
      (S.base.coefficients (S.directZero ρ)).h0 (p a) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change _ = S.directZero ρ (p a) x.val
    rw [S.directZero_comp]
    rfl
  unfold NormalInclusion.invariantRoots
  rw [← h,e.charpoly_conj]

end FiberSequence

variable [FiniteDimensional ℂ V] [T2Space A] [IsTopologicalGroup A] [CompactSpace B]

theorem NormalInclusion.trivial_roots [Subsingleton B] (N : NormalInclusion j)
    (ρ : Representation ℂ A V) (a : A) :
    N.invariantRoots ρ a = (ρ a).charpoly.roots := by
  have m (v : V) : v ∈ (pull ρ j).invariants := by
    intro g
    rw [Subsingleton.elim g 1,map_one,End.one_apply]
  let e : (pull ρ j).invariants ≃ₗ[ℂ] V :=
    LinearEquiv.ofBijective (pull ρ j).invariants.subtype
      ⟨Subtype.val_injective,fun v => ⟨⟨v,m v⟩,rfl⟩⟩
  have h : e.conj ((N.coefficients ρ).h0 a) = ρ a := by
    apply LinearMap.ext
    intro v
    exact congrArg (ρ a) (e.apply_symm_apply v)
  unfold NormalInclusion.invariantRoots
  rw [← h,e.charpoly_conj]

end CatLib.Frobenius.External.Companion
