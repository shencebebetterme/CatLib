/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:05:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CupFrobenius

/-! # Reciprocal eigenvalues for the punctured sphere

A nonzero parabolic eigenclass with eigenvalue λ forces qλ to occur
for inverse Frobenius on ordinary cohomology. Otherwise the difference
operator would be onto on the parabolic subspace. The corrected cup
primitive would then contradict nondegeneracy.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {A B V K : Type} [Group A] [TopologicalSpace A] [T2Space A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [CompactSpace B]
    [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K}
    {j : B →* A} {ρ : Representation ℂ A V} {D : Set B} {q r : ℕ} {a : A}

private theorem solve_on_stable [FiniteDimensional ℂ V]
    {T : End ℂ V} {l : ℂ} (ne : ¬ T.HasEigenvalue l)
    (U : Submodule ℂ V) (stable : ∀ x ∈ U, T x ∈ U) {x : V} (m : x ∈ U) :
    ∃ y ∈ U, T y = x + l • y := by
  let F : End ℂ U := T.restrict stable - l • LinearMap.id
  have inj : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro v e
    have a : T v.val - l • v.val = 0 := congrArg Subtype.val e
    by_contra h
    exact ne (End.hasEigenvalue_iff.mpr fun he => h (Subtype.ext
      (show v.val ∈ (⊥ : Submodule ℂ V) from he ▸
        (show v.val ∈ T.eigenspace l from End.mem_eigenspace_iff.mpr (sub_eq_zero.mp a)))))
  obtain ⟨y,u⟩ := LinearMap.injective_iff_surjective.mp inj ⟨x,m⟩
  exact ⟨y,y.2,sub_eq_iff_eq_add.mp (show T y.val - l • y.val = x from congrArg Subtype.val u)⟩

omit [CompactSpace B] in
theorem adicCocycles.representatives {α : Representation ℂ B V} {z w : adicCocycles κ α}
    (h : mkClass κ α z = mkClass κ α w) :
    ∃ u, ∀ x, eval x z = eval x w + (α x u - u) := by
  have t : mkClass κ α (z - w) = 0 := by rw [map_sub (mkClass κ α),h,sub_self]
  obtain ⟨u,e⟩ := (class_zero _).mp t
  refine ⟨u,fun x => ?_⟩
  rw [e]
  exact (add_sub_cancel (eval x w) (eval x z)).symm

namespace NormalInclusion

variable (N : NormalInclusion j)

local notation "α" => pull ρ j

theorem stable_parabolic (c : PlaceContinuous κ ρ) (f : N.Peripheral a D q)
    (triv : ∀ x ∈ D, α (x^r) = 1) :
    ∀ x ∈ parabolicClasses κ α D r,
      (N.coefficients ρ).h1 (κ := κ) (c.comp N.continuous) a⁻¹ x ∈ parabolicClasses κ α D r := by
  rintro _ ⟨z,h,rfl⟩
  rw [CoefficientAction.h1_class]
  exact ⟨_,N.power_action f triv h,rfl⟩

variable {I : Type} [Finite I] {p ℓ : ℕ} [Fact ℓ.Prime] {ι : ℂ ≃+* PadicAlgCl ℓ}
    (S : SpherePresentation I B p) [T2Space B] [FiniteDimensional ℂ V]
    (P : InvariantForm ρ)

local notation "T" => CoefficientAction.z1 ι.toRingHom (N.coefficients ρ)

include P in
theorem reciprocal_eigenvalue (hp : ℓ.Coprime p) (hr : 0 < r)
    (c : PlaceContinuous ι.toRingHom ρ) (f : N.Peripheral a S.punctures q)
    (triv : ∀ x ∈ S.punctures, α (x^r) = 1)
    [FiniteDimensional ℂ (adicH1 ι.toRingHom α)]
    {l : ℂ} {x : adicH1 ι.toRingHom α}
    (hx : x ∈ parabolicClasses ι.toRingHom α S.punctures r)
    (ev : End.HasEigenvector
      ((N.coefficients ρ).h1 (κ := ι.toRingHom) (c.comp N.continuous) a) l x) :
    End.HasEigenvalue ((N.coefficients ρ).h1 (κ := ι.toRingHom)
      (c.comp N.continuous) a⁻¹) (q * l) := by
  obtain ⟨z,hz,rfl⟩ := hx
  have ex := End.mem_eigenspace_iff.mp ev.1
  rw [CoefficientAction.h1_class,← map_smul] at ex
  obtain ⟨v,hv⟩ := representatives ex
  have cy : PlaceContinuous ι.toRingHom α := c.comp N.continuous
  obtain ⟨w,hw,bad⟩ := (P.pullForm j).nondegenerate S hp hr cy triv z hz ev.2
  by_contra ne
  obtain ⟨_,⟨y,hy,rfl⟩,e⟩ := solve_on_stable ne _ (N.stable_parabolic c f triv)
    (x := mkClass ι.toRingHom α w) ⟨w,hw,rfl⟩
  rw [CoefficientAction.h1_class,← map_smul,← map_add] at e
  obtain ⟨u,hu⟩ := representatives e
  obtain ⟨b,hb⟩ := (P.pullForm j).has_primitive S hp cy (T a z) y
  obtain ⟨m,hm,n⟩ := P.obstruction N hb (w := w) (l := l) (u := u) (v := v)
    (fun g => by rw [hv,map_smul]) (fun g => by rw [hu,map_add,map_smul]) f triv hz hy
  exact bad m hm n

end NormalInclusion

end CatLib.Frobenius.External.Companion
