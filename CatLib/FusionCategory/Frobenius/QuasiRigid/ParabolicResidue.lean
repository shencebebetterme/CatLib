/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 07:22:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.MarkedSpan

/-! # The scalar residue with nontrivial monodromy away from the distinguished point
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module LinearMap adicCocycles
variable {B V K : Type} [Group B] [TopologicalSpace B]
  [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K}
  {α : Representation ℂ B V} {D : Set B} {g : B}
variable {t : B}

namespace InvariantForm
variable (P : InvariantForm α) (z : adicCocycles κ α)

theorem local_unit (nz : mkClass κ α z ≠ 0)
    (span : LocalSpan κ (P.extension z) D t) :
    (0,1) ∈ (localCocycles κ (P.extension z) D).map (eval t) := by
  by_contra h
  obtain ⟨f,hf,e⟩ := LinearMap.exists_extend_of_notMem
    (0 : (localCocycles κ (P.extension z) D).map (eval t) →ₗ[ℂ] ℂ) h 1
  have inv := span f fun y hy => DFunLike.congr_fun hf ⟨_,y,hy,rfl⟩
  exact nz ((class_zero z).mpr ⟨_,fun g => (P.principal_at z f e (inv g)).symm⟩)

theorem scalar_zero {y : adicCocycles κ (P.extension z)}
    (hz : ExactAt z g) (hy : ExactAt y g) (h : (eval g y).1 = 0) :
    (eval g y).2 = 0 := by
  obtain ⟨v,u⟩ := hz
  obtain ⟨⟨x,r⟩,e⟩ := hy
  rw [e] at h ⊢
  change α g x - x = 0 at h
  change r + P.form (eval g z) (α g x) - r = 0
  rw [u,map_sub,LinearMap.sub_apply,P.invariant,sub_eq_zero.mp h,sub_self,add_zero,sub_self]

def localGraph (D : Set B) (t : B) : Submodule ℂ (adicH1 κ α × ℂ) where
  carrier := {p | ∃ y ∈ localCocycles κ (P.extension z) D,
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

theorem local_zero [FiniteDimensional ℂ V] (rel : ScalarRelation κ D t) (c : PlaceContinuous κ α)
    (triv : P.extension z t = 1) (loc : ∀ g ∈ D, ExactAt z g)
    {r : ℂ} (h : (0,r) ∈ P.localGraph z D t) : r = 0 := by
  obtain ⟨y,hy,e,u⟩ := h
  obtain ⟨v,hv⟩ := (class_zero (P.project y)).mp e
  let d := delta (P.continuous_extension z c) (v,0)
  let w := y-d
  have h0 (g : B) : (eval g w).1 = 0 := by
    change (eval g y).1 - (α g v - v) = 0
    rw [hv]
    exact sub_self _
  have h1 : eval t w = eval t y := by
    change eval t y - eval t d = eval t y
    unfold d
    rw [eval_delta,triv,End.one_apply,sub_self,sub_zero]
  have a := rel (fun g => (eval g w).2)
    ((adicCocycles.continuous w).map (LinearMap.snd ℂ V ℂ)) (by
      intro g b
      simp only [law]
      change (eval b w).2 + P.form (eval g z) (α g (eval b w).1) + _ = _
      rw [h0,map_zero,map_zero,add_zero,add_comm])
    (fun g m => P.scalar_zero z (loc g m) ((hy g m).sub (show ExactAt d g from ⟨(v,0),rfl⟩)) (h0 g))
  rw [h1,u] at a
  exact a

end InvariantForm

end CatLib.Frobenius.External.Companion
