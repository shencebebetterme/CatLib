/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 11:31:56 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.CyclicOrbit.Weight

/-! # Schur tests for conjugacy and weights in the center -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory GradedVec SubgroupDatum
open scoped Classical TensorProduct
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {G k : Type} [Group G] [Field k]
local notation "V" => Untwisted k G
local notation "Z" => Center (Untwisted k G)
local notation "h₀" => trivialTwist k G

open FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center braidedFusionCenter
variable [IsAlgClosed k] {X : Center (Untwisted k G)} [Simple X]

theorem scalar_on_fibres
    (f : ∀ a : G, Module.End k (X.1.obj.obj ⟨a⟩))
    (comm : ∀ {a b : G} (x : G) (p : a*x=x*b) (v : X.1.obj.obj ⟨a⟩),
      f b (centralTransport X x p v) = centralTransport X x p (f a v)) :
    ∃ c : k, ∀ (a : G) (v : X.1.obj.obj ⟨a⟩), c • v = f a v := by
  let u : X ⟶ X := homOfTransport (ObjectProperty.homMk (Discrete.natTrans fun ⟨a⟩ =>
    ModuleCat.ofHom (f a))) comm
  obtain ⟨c,hc⟩ := endomorphism_simple_eq_smul_id k u
  exact ⟨c,fun a v => congrArg (fun z : X ⟶ X => z.f.hom.app ⟨a⟩ v) hc⟩

theorem HasFlux.conjugate {a b : G} (ha : HasFlux X a) (hb : HasFlux X b) : IsConj a b := by
  let f (d : G) : Module.End k (X.1.obj.obj ⟨d⟩) := if IsConj a d then LinearMap.id else 0
  obtain ⟨c,e⟩ := scalar_on_fibres (X := X) f (by
    intro d l x p v
    have h : IsConj l d := isConj_iff.mpr ⟨x,by rw [← p,mul_inv_cancel_right]⟩
    have eq : IsConj a l ↔ IsConj a d := ⟨fun t => t.trans h,fun t => t.trans h.symm⟩
    simp only [f,eq]
    split <;> simp)
  obtain ⟨v,nv⟩ := exists_ne (0 : X.1.obj.obj ⟨a⟩)
  obtain ⟨w,nw⟩ := exists_ne (0 : X.1.obj.obj ⟨b⟩)
  have one : c = 1 := smul_left_injective k nv (by simpa only [f,ite_eq_left (IsConj.refl a),LinearMap.id_apply,one_smul] using e a v)
  by_contra bad
  exact nw (by simpa only [one,one_smul,f,ite_eq_right bad,LinearMap.zero_apply] using e b w)

theorem scalar_at_one (f : Module.End k (X.1.obj.obj ⟨1⟩))
    (comm : ∀ x v, f (returnMap X x v) = returnMap X x (f v)) :
    ∃ c : k, ∀ v, c • v = f v := by
  let u (a : G) : Module.End k (X.1.obj.obj ⟨a⟩) := if h : a = 1 then h.symm ▸ f else 0
  have d : u 1 = f := dite_eq_left rfl
  obtain ⟨c,e⟩ := scalar_on_fibres (X := X) u (by
    intro a b x p v
    have eq : a = 1 ↔ b = 1 := by
      constructor
      · rintro rfl; simpa using p.symm
      · rintro rfl; simpa using p
    by_cases h : a = 1
    · obtain rfl := eq.mp h
      subst a
      rw [d]
      exact comm x v
    simp [u,h,mt eq.mpr h])
  exact ⟨c,d ▸ e 1⟩

theorem class_sum_scalar [Fintype G] (a : G) :
    ∃ c : k, ∀ v, c • v = ∑ g : G, returnMap X (g*a*g⁻¹) v := by
  let f := ∑ g : G, returnMap X (g*a*g⁻¹)
  have comm (x : G) (v) : f (returnMap X x v) = returnMap X x (f v) := by
    simp only [f,LinearMap.sum_apply,map_sum,return_mul]
    refine Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun g => ?_
    simp [mul_assoc]
  obtain ⟨c,e⟩ := scalar_at_one (X := X) f comm
  exact ⟨c,fun v => by rw [e]; simp only [f,LinearMap.sum_apply]⟩

end CatLib.TwistedGradedVec