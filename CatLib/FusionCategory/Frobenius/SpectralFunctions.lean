/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:50:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SeparatedWeights

/-! # Spectral separation on spaces of scalar functions -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Spectrum

variable {V W E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup E] [Module ℂ E] {S : End ℂ V} {T : End ℂ W} {R : End ℂ E}
    {a b : ℂ} {x : V} {y : W}

/-- Functions on an infinite set can have an operator without a complete
eigenbasis. Only the algebraic sum of generalized eigenspaces is used. -/
def part (S : End ℂ V) (P : Set ℂ) : Submodule ℂ V :=
  ⨆ a ∈ P, S.maxGenEigenspace a

theorem separate {P Q : Set ℂ} (e : Disjoint P Q) (h : x ∈ part S P) (k : x ∈ part S Q) :
    x = 0 := Submodule.disjoint_def.mp (S.independent_maxGenEigenspace.disjoint_biSup_biSup e) x h k

variable [FiniteDimensional ℂ V]

theorem into {P : Set ℂ} (h : ∀ a, S.HasEigenvalue a → a ∈ P)
    (L : V →ₗ[ℂ] W) (t : ∀ x, T (L x) = L (S x)) (x : V) : L x ∈ part T P := by
  refine cases S (fun x => L x ∈ part T P) ?_ (by simp)
    (fun x y hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy) x
  intro a v hv
  by_cases n : v = 0
  · simp [n]
  have m : L v ∈ T.maxGenEigenspace a :=
    End.mapsTo_genEigenspace_of_comp L (LinearMap.ext t) a ⊤ hv
  exact (le_iSup₂ (f := fun a _ => T.maxGenEigenspace a) a (h a (value hv n))) m

theorem dual_value (h : End.HasEigenvalue S.dualMap a) : S.HasEigenvalue a := by
  rw [End.hasEigenvalue_iff,End.eigenspace_def,Ne,LinearMap.ker_eq_bot,
    LinearMap.injective_iff_surjective]
  intro s
  obtain ⟨l,e,n⟩ := h.exists_hasEigenvector
  apply n
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := s x
  have m : l (S y) = a • l y := DFunLike.congr_fun (End.mem_eigenspace_iff.mp e) y
  rw [LinearMap.sub_apply,LinearMap.smul_apply,End.one_apply,map_sub,map_smul,m,sub_self]
  rfl

variable {X : Type}

def forward (α : X → X) : End ℂ (X → ℂ) where
  toFun z := z ∘ α
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem scalar {P : Set ℂ} (h : ∀ a, S.HasEigenvalue a → a ∈ P)
    {α : X → X} {z : X → V} (e : ∀ x, z (α x) = S (z x)) (l : Dual ℂ V) :
    (fun x => l (z x)) ∈ part (forward α) P := by
  let L : Dual ℂ V →ₗ[ℂ] X → ℂ := LinearMap.pi fun x => LinearMap.applyₗ (z x)
  exact into (S := S.dualMap) (fun a k => h a (dual_value k)) L
    (fun u => funext fun x => congrArg u (e x)) l

def circle : Set ℂ := {a | ‖a‖ = 1}

variable [FiniteDimensional ℂ W]

def change (U : End ℂ W) (A : (End ℂ V)ˣ) : End ℂ (V →ₗ[ℂ] W) where
  toFun X := (U.comp X).comp A.inv
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem change_apply (U : End ℂ W) (A : (End ℂ V)ˣ) (L : V →ₗ[ℂ] W) (x) :
    change U A L x = U (L (A.inv x)) := rfl

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem change_spec (U : End ℂ W) (A : (End ℂ V)ˣ) (L : V →ₗ[ℂ] W) (x) :
    change U A L (A.val x) = U (L x) := by
  rw [change_apply,← End.mul_apply,A.inv_val,End.one_apply]

theorem change_radial (U : End ℂ W) (A : (End ℂ V)ˣ) (L : V →ₗ[ℂ] W) (x) :
    radial (change U A) L (radial A.val x) = radial U (L x) :=
  (multiply (LinearMap.id (M := V →ₗ[ℂ] W)) (S := change U A) (T := A.val) (R := U)
    (fun X x => (change_spec U A X x).symm) L x).symm

theorem change_pure {U : End ℂ W} {A : (End ℂ V)ˣ}
    (h : radial U = 1) (e : radial A.val = 1) : radial (change U A) = 1 := by
  apply LinearMap.ext
  intro L
  apply LinearMap.ext
  intro x
  simpa only [h,e,End.one_apply] using change_radial U A L x

theorem change_outside {U : End ℂ W} {A : (End ℂ V)ˣ}
    (h : radial U = 1) (e : Surjective (diff A.val)) :
    ∀ a, (change U A).HasEigenvalue a → a ∈ circleᶜ := by
  intro a m c
  obtain ⟨L,t,n⟩ := m.exists_hasEigenvector
  apply n
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := e y
  have k := change_radial U A L x
  rw [radial_apply (End.eigenspace_le_maxGenEigenspace t),show ‖a‖ = 1 from c,
    Complex.ofReal_one,one_smul,h,End.one_apply] at k
  rw [diff,LinearMap.sub_apply,map_sub,k,End.one_apply,sub_self]
  rfl

end Spectrum

end CatLib.Frobenius.Growth
