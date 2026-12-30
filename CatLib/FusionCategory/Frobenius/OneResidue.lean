/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 02:21:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ParabolicSpectrum

/-! # A single residue of an extension of coefficient systems

Let D be the inertia to kill and let t represent the remaining
puncture. For a nonzero deformation, any realization of all differences
of coefficients as residues at t gives a lift with residue (0,1).
Its projection is a cocycle with zero residue. The absence of a
scalar character ramified at just this puncture makes the scalar
residue of the lift depend only on the projected class.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {B V K : Type} [Group B] [TopologicalSpace B]
  [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K}
  {α : Representation ℂ B V} {D : Set B} {t : B}

def vanishing (κ : ℂ →+* K) (α : Representation ℂ B V) (D : Set B) :
    Submodule ℂ (adicCocycles κ α) where
  carrier := {z | ∀ x ∈ D, eval x z = 0}
  zero_mem' _ _ := map_zero _
  add_mem' {x y} h k g m := by rw [map_add,h _ m,k _ m,add_zero]
  smul_mem' a x h g m := by rw [map_smul,h _ m,smul_zero]

def vanishingClasses (κ : ℂ →+* K) (α : Representation ℂ B V) (D : Set B) :
    Submodule ℂ (adicH1 κ α) := (vanishing κ α D).map (mkClass κ α)

def residuesAt (κ : ℂ →+* K) (α : Representation ℂ B V) (D : Set B) (t : B) :
    Submodule ℂ V := (vanishing κ α D).map (eval t)

/-- The annihilator of the residue space consists of invariant forms. -/
def ResidueSpan (κ : ℂ →+* K) (α : Representation ℂ B V) (D : Set B) (t : B) : Prop :=
  ∀ f : Module.Dual ℂ V, (∀ x ∈ residuesAt κ α D t, f x = 0) →
    ∀ g v, f (α g v) = f v

/-- Continuous additive characters unramified away from t also
vanish at t. -/
def ScalarRelation (κ : ℂ →+* K) (D : Set B) (t : B) : Prop :=
  ∀ f : B → ℂ, PlaceContinuous κ f → (∀ g h, f (g*h) = f g + f h) →
    (∀ x ∈ D, f x = 0) → f t = 0

namespace InvariantForm

variable (P : InvariantForm α) (z : adicCocycles κ α)

theorem unit_residue (nz : mkClass κ α z ≠ 0)
    (span : ResidueSpan κ (P.extension z) D t) :
    (0,1) ∈ residuesAt κ (P.extension z) D t := by
  by_contra h
  obtain ⟨f,hf,e⟩ := LinearMap.exists_extend_of_notMem
    (0 : residuesAt κ (P.extension z) D t →ₗ[ℂ] ℂ) h 1
  have inv := span f fun x hx => DFunLike.congr_fun hf ⟨x,hx⟩
  exact nz ((class_zero z).mpr ⟨_,fun g => (P.principal_at z f e (inv g)).symm⟩)

def projected : adicCocycles κ (P.extension z) →ₗ[ℂ] adicCocycles κ α where
  toFun := P.project
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The class and its scalar residue, kept together so that we do not
need to choose a section of the projection. -/
def residueGraph (D : Set B) (t : B) : Submodule ℂ (adicH1 κ α × ℂ) where
  carrier := {p | ∃ y ∈ vanishing κ (P.extension z) D,
    mkClass κ α (P.project y) = p.1 ∧ eval t y = (0,p.2)}
  zero_mem' := ⟨0,Submodule.zero_mem _,map_zero _,map_zero _⟩
  add_mem' := by
    rintro p q ⟨u,hu,e,h⟩ ⟨v,hv,d,k⟩
    refine ⟨u+v,Submodule.add_mem _ hu hv,?_,by rw [map_add,h,k]; simp⟩
    change mkClass κ α (P.project u + P.project v) = p.1 + q.1
    rw [map_add,e,d]
  smul_mem' := by
    rintro a p ⟨u,hu,e,h⟩
    refine ⟨a • u,Submodule.smul_mem _ a hu,?_,by rw [map_smul,h]; simp⟩
    change mkClass κ α (a • P.project u) = a • p.1
    rw [map_smul,e]

theorem residue_mem {x : adicH1 κ α} {r : ℂ}
    (h : (x,r) ∈ P.residueGraph z D t) : x ∈ vanishingClasses κ α D := by
  obtain ⟨u,hu,e,_⟩ := h
  exact ⟨P.project u,fun g hg => congrArg Prod.fst (hu g hg),e⟩

theorem residue_zero [FiniteDimensional ℂ V] (rel : ScalarRelation κ D t) (c : PlaceContinuous κ α)
    (triv : ∀ x ∈ insert t D, P.extension z x = 1)
    {r : ℂ} (h : (0,r) ∈ P.residueGraph z D t) : r = 0 := by
  obtain ⟨y,hy,e,u⟩ := h
  obtain ⟨v,hv⟩ := (class_zero (P.project y)).mp e
  let d := delta (P.continuous_extension z c) (v,0)
  let w := y-d
  have h0 (g : B) : (eval g w).1 = 0 := by
    change (eval g y).1 - (α g v - v) = 0
    rw [hv]
    exact sub_self _
  have h1 (g : B) (m : g ∈ insert t D) : eval g w = eval g y := by
    change eval g y - eval g d = eval g y
    unfold d
    rw [eval_delta,triv _ m,End.one_apply,sub_self,sub_zero]
  have a := rel (fun g => (eval g w).2)
    ((adicCocycles.continuous w).map (LinearMap.snd ℂ V ℂ)) (by
      intro g b
      simp only [law]
      change (eval b w).2 + P.form (eval g z) (α g (eval b w).1) + _ = _
      rw [h0,map_zero,map_zero,add_zero,add_comm])
    (fun g m => by rw [h1 _ (Set.mem_insert_of_mem _ m),hy _ m]; rfl)
  rw [h1 _ (Set.mem_insert _ _),u] at a
  exact a

end InvariantForm

end CatLib.Frobenius.External.Companion
