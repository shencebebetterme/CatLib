/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:34:04 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Modules.Evaluation

/-! # The action on the unit is the ordinary underlying vector space -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
namespace SchemeAction
open Bimonad.Induced Functor.OplaxMonoidal
variable {k : Type u} [Field k] {D : Type*} [Category* D] [TensorCategory k D]
  {T : Monad D} [IsBimonad T]
local notation "K" => T.obj (𝟙_ D)
local notation "U" => 𝟙_ D
local notation "F" => T.toFunctor
open scoped TensorProduct
variable {H : Type u} [Ring H] [HopfAlgebra k H]
variable {V W : FiniteModuleRep k H} (s : Family k H T)
namespace Family
open FiniteModuleRep Preadditive
variable {X Y : D}

theorem unit_target (Y : D) (b : H →ₗ[k] (Y ⟶ 𝟙_ D)) :
    ∃! f : Y ⟶ T.obj (𝟙_ D), ∀ h, f ≫ s.op (𝟙_ D) h ≫ η (F) = b h := by
  let e := LinearEquiv.ofBijective (s.toFunctions.trace T) s.dual
  obtain ⟨g,v,t⟩ := coregular s.trivial (b.comp e.symm.toLinearMap)
  have q (p : K ⟶ U) : p ▷ (U) ≫ (λ_ _).hom = (ρ_ _).hom ≫ p := by
    rw [unitors_equal,rightUnitor_naturality]
  refine ⟨g ≫ (ρ_ _).hom,fun h => ?_,fun f r => ?_⟩
  · change (g ≫ (ρ_ _).hom) ≫ e h = _
    rw [assoc,← q]
    exact (v (e h)).trans (congrArg b (e.symm_apply_apply h))
  · have w : f ≫ (ρ_ _).inv = g := by
      apply t
      intro p
      obtain ⟨h,rfl⟩ := e.surjective p
      rw [q,assoc,Iso.inv_hom_id_assoc]
      exact (r h).trans (congrArg b (e.symm_apply_apply h)).symm
    rw [← w,assoc,Iso.inv_hom_id,comp_id]

theorem unit_ext {f g : Y ⟶ T.obj (𝟙_ D)}
    (h : ∀ r, f ≫ s.op (𝟙_ D) r ≫ η (F) = g ≫ s.op (𝟙_ D) r ≫ η (F)) : f = g :=
  (s.unit_target Y ((Linear.leftComp k (U) g).comp (s.toFunctions.trace T))).unique h
    (fun _ => rfl)

theorem unit_points (V : FiniteModuleRep k H) (Y : D)
    (c : V.V →ₗ[k] (Y ⟶ 𝟙_ D)) :
    ∃! f : Y ⟶ s.act V (𝟙_ D), ∀ v, f ≫ s.ev V (𝟙_ D) v ≫ η (F) = c v := by
  have q (v : V.V) := s.unit_target Y (c.comp (V.eval v))
  let m : V.V →ₗ[k] (Y ⟶ K) := {
    toFun v := (q v).choose
    map_add' u v := s.unit_ext fun r => by
      rw [add_comp,(q u).choose_spec.1,(q v).choose_spec.1,(q _).choose_spec.1]
      simp only [LinearMap.comp_apply,eval_apply,map_add]
    map_smul' r v := s.unit_ext fun h => by
      rw [Linear.smul_comp,(q v).choose_spec.1,(q _).choose_spec.1]
      simp only [LinearMap.comp_apply,eval_apply,map_smul,RingHom.id_apply] }
  have e (v : V.V) (h : H) : m v ≫ s.op (U) h ≫ η (F) = c (V.ρ h v) := (q v).choose_spec.1 h
  have a (h : H) (v : V.V) : m (V.ρ h v) = m v ≫ s.op (U) h := by
    apply s.unit_ext
    intro g
    rw [e,assoc,← assoc (s.op _ h),← s.mul,e,s.comm.is_comm.comm h g,map_mul,
      Module.End.mul_apply]
  let P := s.space V (U)
  refine ⟨P.lift m a,fun v => ?_,fun f h => ?_⟩
  · have r := e v 1
    rw [s.one,id_comp,map_one,Module.End.one_apply] at r
    exact (P.lift_eval_assoc m a v _).trans r
  · apply P.ext
    intro v
    rw [P.lift_eval]
    apply s.unit_ext
    intro r
    rw [e,assoc,← assoc (P.eval v),← P.comm]
    exact h _

end Family
end SchemeAction
end CatLib