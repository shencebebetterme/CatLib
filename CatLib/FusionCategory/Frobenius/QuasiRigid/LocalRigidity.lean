/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 07:55:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.TameLocalWeight
public import CatLib.FusionCategory.Frobenius.FiniteDetection
public import CatLib.FusionCategory.Frobenius.LeadingBounds

/-! # Local conditions under passage to an image
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module LinearMap adicCocycles
variable {A B V K : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
  [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K} {p : ℕ}
  {j : B →* A} {ρ : Representation ℂ A V} {α : Representation ℂ B V}
  {D : Set B} {x y : B}

theorem TameGenerator.map {I : Subgroup B} (h : TameGenerator p I x)
    (f : B →* A) (c : Continuous f) : TameGenerator p (I.map f) (f x) := by
  refine ⟨⟨x,h.1,rfl⟩,?_⟩
  intro L cl kill m
  exact Subgroup.map_le_iff_le_comap.mpr
    (h.2 _ (cl.preimage c) (fun y hy k => kill _ ⟨y,hy,rfl⟩ (k.map f c)) m)

omit [TopologicalSpace A] [TopologicalSpace B] in
theorem FixedBound.of_pull {I : Subgroup B}
    (h : FixedBound (pull ρ j) I x) : FixedBound ρ (I.map j) (j x) :=
  fun v l inv => h v l fun b m => inv _ ⟨b,m,rfl⟩

/-- A conjugate of a procyclic subgroup generated at one of the markings,
including the identity even when there are no markings. -/
def Covered (D : Set B) (y : B) : Prop :=
  y = 1 ∨ ∃ x ∈ D, ∃ b : B, y ∈ closure (Subgroup.zpowers (b*x*b⁻¹) : Set B)

theorem adicCocycles.ExactAt.cyclic {z : adicCocycles κ α} (h : ExactAt z x)
    (c : PlaceContinuous κ α) (m : y ∈ closure (Subgroup.zpowers x : Set B)) :
    ExactAt z y := by
  obtain ⟨v,hv⟩ := h
  let w := z - delta c v
  have cl : IsClosed (zeros w : Set B) := (adicCocycles.continuous w).closed_equal (.const 0)
  have inc : Subgroup.zpowers x ≤ zeros w := Subgroup.zpowers_le.mpr (sub_eq_zero.mpr hv)
  exact ⟨v,sub_eq_zero.mp (show eval y w = 0 from closure_minimal inc cl m)⟩

theorem Covered.exactAt {z : adicCocycles κ α} (m : Covered D y) (c : PlaceContinuous κ α)
    (loc : ∀ x ∈ D, ExactAt z x) : ExactAt z y := by
  rcases m with rfl | ⟨x,hx,b,h⟩
  · exact exact_of_zero (eval_one z)
  exact ((loc x hx).conjugate b).cyclic c h

/-- Vanishing of the continuous parabolic cohomology group. -/
def LocalRigid (κ : ℂ →+* K) (α : Representation ℂ B V) (D : Set B) : Prop :=
  localClasses κ α D = ⊥

theorem localRigid_iff : LocalRigid κ α D ↔
    ∀ z : adicCocycles κ α, (∀ g ∈ D, ExactAt z g) → mkClass κ α z = 0 := by
  constructor
  · intro h z hz
    simpa only [show localClasses κ α D = ⊥ from h,Submodule.mem_bot] using mk_local.mpr hz
  intro h
  apply eq_bot_iff.mpr
  intro x m
  obtain ⟨z,rfl⟩ := adicCocycles.onto x
  simpa only [Submodule.mem_bot] using h z (mk_local.mp m)

end CatLib.Frobenius.External.Companion
