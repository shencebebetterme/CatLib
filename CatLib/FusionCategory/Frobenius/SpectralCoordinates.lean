/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:51:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SpectralFunctions
public import CatLib.FusionCategory.Frobenius.PrimitiveCommutant

/-! # Spectral tests on discrete four-point coordinates -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Coordinates
open Spectrum Sphere Hodge.Weighted groupCohomology
variable {r ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ} {P : Set ℂ}
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {α : FreePair → FreePair} {σ : Representation ℂ (Ordered r 4) V}

def loops (r : ℕ) := pairHom (Four.zero r) (Four.one r)

/-- Lift each scalar coordinate to a continuous function at the chosen
place, and use only the indicated generalized weights. -/
def Reads (κ : ℂ ≃+* PadicAlgCl ℓ) (α : FreePair → FreePair) (P : Set ℂ)
    (v : Ordered r 4 → V) : Prop :=
  ∀ l : Dual ℂ V, ∃ a : FreePair → ℂ, Continuous (fun x => κ (a x)) ∧
    a ∈ part (forward α) P ∧ ∀ g, a (incl _ g) = l (v (loops r g))

variable {v w : Ordered r 4 → V}

theorem Reads.map (h : Reads κ α P v) (L : V →ₗ[ℂ] W) :
    Reads κ α P (fun g => L (v g)) := fun l => h (l.comp L)

theorem Reads.zero : Reads κ α P (fun _ : Ordered r 4 => (0 : V)) :=
  fun _ => ⟨0,by simp; exact continuous_const,Submodule.zero_mem _,fun _ => by simp⟩

theorem Reads.add (h : Reads κ α P v) (k : Reads κ α P w) :
    Reads κ α P (fun g => v g + w g) := by
  intro l
  obtain ⟨a,c,m,e⟩ := h l
  obtain ⟨b,d,n,q⟩ := k l
  exact ⟨a+b,by simp only [Pi.add_apply,map_add]; exact c.add d,
    Submodule.add_mem _ m n,fun g => by rw [Pi.add_apply,e,q,map_add]⟩

theorem Reads.pi {J : Type} [Fintype J] {z : J → Ordered r 4 → V}
    (h : ∀ i, Reads κ α P (z i)) : Reads κ α P (fun g i => z i g) := by
  have aux (s : Finset J) : Reads κ α P (fun g => ∑ i ∈ s, Pi.single i (z i g)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (Reads.zero (V := J → V) (r := r) (κ := κ) (α := α) (P := P))
    | @insert i s m ih =>
      simp_rw [Finset.sum_insert m]
      exact ((h i).map (LinearMap.single ℂ (fun _ : J => V) i)).add ih
  convert aux Finset.univ using 1
  funext g i
  simp [Finset.sum_apply,Pi.single_apply]

theorem Reads.trivial (h : Reads κ α circle v) (k : Reads κ α circleᶜ v)
    (g : FreeGroup (Fin 2)) : v (loops r g) = 0 := by
  by_contra n
  obtain ⟨l,e⟩ := Module.Projective.exists_dual_eq_one ℂ n
  obtain ⟨a,c,m,ea⟩ := h l
  obtain ⟨b,d,u,eb⟩ := k l
  have ab : a = b := by
    funext x
    apply κ.injective
    exact (incl_dense _).induction_on x (isClosed_eq c d) fun i => by rw [ea,eb]
  subst b
  rw [← ea,separate disjoint_compl_right m u,Pi.zero_apply] at e
  exact zero_ne_one e

variable [FiniteDimensional ℂ V]

theorem of_matrix {S : End ℂ V} (h : ∀ a, S.HasEigenvalue a → a ∈ P)
    {z : FreePair → V} (c : PlaceContinuous κ.toRingHom z)
    (e : ∀ x, z (α x) = S (z x)) {w : Ordered r 4 → W} (L : V →ₗ[ℂ] W)
    (q : ∀ g, L (z (incl _ g)) = w (loops r g)) : Reads κ α P w := by
  intro l
  refine ⟨_,c (l.comp L),scalar h e (l.comp L),?_⟩
  intro g
  exact congrArg l (q g)

def Level (κ : ℂ ≃+* PadicAlgCl ℓ) (α : FreePair → FreePair)
    (σ : Representation ℂ (Ordered r 4) V) : Prop :=
  ∀ z, Reads κ α circle (Hodge.Weighted.diff σ z)

theorem core (hr : 0 < r) (s : σ.IsSemisimpleRepresentation) (u : Level κ α σ)
    {b : cocycles₁ (Rep.of σ)} (h : Reads κ α circleᶜ b.val) : Core b 0 := by
  rw [core_iff_respects hr s]
  refine ⟨(Hodge.Weighted.support b).toSubmodule.zero_mem,?_⟩
  intro L a z k
  have m : Reads κ α circleᶜ (Hodge.Weighted.diff σ z) := by
    rw [← show (fun g => L (b g)) = Hodge.Weighted.diff σ z from funext (k.all a)]
    exact h.map L
  have f := (u z).trivial m
  have i := f (FreeGroup.of 0)
  have j := f (FreeGroup.of 1)
  rw [loops,pairHom_first] at i
  rw [loops,pairHom_second] at j
  exact ⟨by rw [k.1,i,map_zero,Hodge.Weighted.diff,map_zero,sub_zero],
    by rw [k.2,j,map_zero,Hodge.Weighted.diff,map_zero,sub_zero]⟩

end Coordinates

end CatLib.Frobenius.Growth
