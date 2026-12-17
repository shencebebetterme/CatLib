/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 22:11:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ReflectionFrame

/-! # Simplicity under reflection

For an invariant subspace of the new central space take its images on
the three arms. The simultaneous inverse image of these subspaces at
the old vertex must be zero or everything by simplicity.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Reflection
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

namespace Frame
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {W : Fin 3 → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  {q : ℂ} (F : Frame V W q)

variable (nq : q ≠ 0)

theorem lift_inj (s : F.Simple) (big : 1 < finrank ℂ V) (h : F.Full)
    (i) : Function.Injective ((F.reflect nq).u i) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w e
  apply h.inj i
  rw [map_zero]
  apply F.no_line s big
  intro j
  have t := F.entries nq j i w
  rw [e,map_zero] at t
  have g := sub_eq_zero.mp ((smul_eq_zero.mp t.symm).resolve_left (inv_ne_zero nq))
  change ∃ c : ℂ, F.u j (F.v j (F.u i w)) = c • F.u i w
  rw [g]
  by_cases eq : j = i
  · subst j
    exact ⟨q-1,by rw [Pi.single_eq_same,map_smul]⟩
  · exact ⟨0,by rw [Pi.single_eq_of_ne eq,smul_zero,map_zero,zero_smul]⟩

theorem full_image (s : F.Simple) (h : F.Full)
    (M : Submodule ℂ F.K) (st : (F.reflect nq).Stable M) (ne : M ≠ ⊥) :
    ∀ i (w : W i), w ∈ M.map ((F.reflect nq).v i) := by
  let N (i) := M.map ((F.reflect nq).v i)
  let P := ⨅ i, (N i).comap (F.v i)
  have arm (j) (w : W j) (hw : w ∈ N j) : F.u j w ∈ P := by
    have hw' : (F.reflect nq).u j w ∈ M := by
      obtain ⟨x,hx,rfl⟩ := hw
      exact st j x hx
    unfold P
    rw [Submodule.mem_iInf]
    intro i
    change F.v i (F.u j w) ∈ N i
    have r : (F.reflect nq).v i ((F.reflect nq).u j w) ∈ N i := ⟨_,hw',rfl⟩
    rw [entries] at r
    have t := (N i).smul_mem q r
    rw [smul_inv_smul₀ nq] at t
    have a : Pi.single j w i ∈ N i := by
      by_cases eq : i = j
      · subst i
        rwa [Pi.single_eq_same]
      rw [Pi.single_eq_of_ne eq]
      exact (N i).zero_mem
    simpa using (N i).add_mem t ((N i).smul_mem (q-1) a)
  have ps : F.Stable P := fun i x hx => arm i _ ((iInf_le (fun i => (N i).comap (F.v i)) i : P ≤ _) hx)
  rcases s P ps with e|e
  · exfalso
    apply ne
    apply eq_bot_iff.mpr
    intro t ht
    rw [Submodule.mem_bot]
    apply Subtype.ext
    funext i
    apply h.inj i
    have g := arm i (t.val i) ⟨t,ht,rfl⟩
    rw [e,Submodule.mem_bot] at g
    exact g.trans (map_zero _).symm
  · intro i w
    obtain ⟨x,rfl⟩ := h.onto i w
    have hx : x ∈ P := by rw [e]; trivial
    exact (iInf_le (fun i => (N i).comap (F.v i)) i : P ≤ _) hx

theorem reflect_full (s : F.Simple) (big : 1 < finrank ℂ V) (h : F.Full) :
    (F.reflect nq).Full := by
  refine ⟨F.lift_inj nq s big h,?_⟩
  intro i w
  by_cases z : w = 0
  · exact ⟨0,(map_zero _).trans z.symm⟩
  have ne : (⊤ : Submodule ℂ F.K) ≠ ⊥ := by
    intro e
    have t : (F.reflect nq).u i w ∈ (⊤ : Submodule ℂ F.K) := trivial
    rw [e,Submodule.mem_bot] at t
    exact z (F.lift_inj nq s big h i (t.trans (map_zero _).symm))
  obtain ⟨x,_,e⟩ := F.full_image nq s h ⊤ (fun _ _ _ => trivial) ne i w
  exact ⟨x,e⟩

theorem reflect_simple (s : F.Simple) (h : F.Full) (q1 : q ≠ 1) :
    (F.reflect nq).Simple := by
  intro M st
  by_cases e : M = ⊥
  · exact .inl e
  right
  apply eq_top_iff.mpr
  intro t _
  have a : (q⁻¹ - 1) • t ∈ M := by
    rw [← (F.reflect nq).balance]
    apply Submodule.sum_mem
    intro i _
    obtain ⟨x,hx,p⟩ := F.full_image nq s h M st e i ((F.reflect nq).v i t)
    rw [← p]
    exact st i x hx
  have b := M.smul_mem (q⁻¹-1)⁻¹ a
  rwa [inv_smul_smul₀ (sub_ne_zero.mpr (inv_ne_one.mpr q1))] at b

end Frame

end CatLib.Frobenius.Reflection
